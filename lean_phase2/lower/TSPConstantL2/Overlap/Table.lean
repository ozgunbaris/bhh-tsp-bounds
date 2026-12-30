/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Limit.Gap2
import TSPConstantL2.Overlap.Discs

/-!
# Proposition O8 (table entry, integration step) and Theorem O9 (corrected cell value)

Statements O8 and O9 of `lean_lower2/PLAN.md` Section 3.3 (Proposition O8 and Theorem O9 of
`gap2/overlap/DESIGN_OVERLAP.md`, Sections 4.10 to 4.12 of the proof note), stated against the
definitions of `TSPConstantL2/Limit/Gap2.lean` as far as they do not need the gap checker.

* `ed_eq_euclidDist`, `disc_eq_cdisk`: the distance and discs of `Overlap/Discs.lean` are the
  phase-1 `euclidDist` and `cdisk` used by `Gap2`.
* `integral_ge_pieces` (Proposition O8, integration step): on pairwise disjoint pieces `P_k` of a
  region `R` on which `γ ≥ 0`, with `γ ≥ c_k ≥ 0` on `P_k` and `a_k ≤ |P_k|` (`volume.real`),
  `∑ c_k a_k ≤ ∫_R γ`. With `c_k = γ_{P'}(Z)` of Lemma O7 and `a_k` the polar area bound
  `|P'|_θ (u_{q+1} - u_q)(r₃^{lo} + (u_q + u_{q+1})/2)` this is `Corr⁻(Z) ≤ ∫ γ_x dx`; the area
  bound of a polar piece is an open item (`RECORD_S1_overlap.md`).
* `cellVal_ge_corrected` (Theorem O9 for one sub-cell): if `L ≤ (1/2) ∫_C ρ (G - FarTab)` (DESIGN
  Proposition 9 with the far-term bound `FarTab`) and at every configuration of `C` the exact
  integrand of `cellVal` is at least `ρ (G - FarTab + Corr)` (Lemma O2 and Proposition O8:
  `E_{p₁} farTerm ≤ FarTab - Corr`), then `L + (1/2) Corr D ≤ cellVal κ c t C` for every
  `D ≤ ∫_C ρ`. `GapEntry2.corrected` builds the entry with `L + Δ`, `Δ ≤ (1/2) Corr D`, so the
  checker of the gap term can store `L_k + Δ_k` and select `S = {k : L_k + Δ_k > 0}` through
  `GapData2.value` (`max (L, 0)`).
* `dLow_le_setIntegral` (Lemma D, third bound): `|C| · inf_C ρ ≤ ∫_C ρ`.
-/

open MeasureTheory Set
open scoped ENNReal

namespace TSPConstantL2.Overlap

noncomputable section

open BHHBounds (Pt euclidDist)
open TSPConstantL2.Gap2

theorem ed_eq_euclidDist (p q : Pt) : ed p q = euclidDist p q := rfl

theorem disc_eq_cdisk (c : Pt) (r : ℝ) : disc c r = TSPConstant.cdisk c r := rfl

/-! ### Proposition O8: integration over the pieces -/

/-- **Proposition O8 (integration step)**: pieces `P_k ⊆ R`, pairwise disjoint, `γ ≥ 0` on `R`,
`γ ≥ c_k ≥ 0` on `P_k`, `a_k ≤ |P_k| < ∞`: `∑ c_k a_k ≤ ∫_R γ`. -/
theorem integral_ge_pieces {ι : Type*} (s : Finset ι) (P : ι → Set Pt) (R : Set Pt) (γ : Pt → ℝ)
    (cP aP : ι → ℝ) (hR : MeasurableSet R) (hP : ∀ k ∈ s, MeasurableSet (P k))
    (hsub : ∀ k ∈ s, P k ⊆ R) (hdisj : (s : Set ι).PairwiseDisjoint P)
    (hγ0 : ∀ x ∈ R, 0 ≤ γ x) (hγ : ∀ k ∈ s, ∀ x ∈ P k, cP k ≤ γ x) (hc0 : ∀ k ∈ s, 0 ≤ cP k)
    (ha : ∀ k ∈ s, aP k ≤ volume.real (P k)) (hfin : ∀ k ∈ s, volume (P k) ≠ ∞)
    (hint : IntegrableOn γ R) :
    ∑ k ∈ s, cP k * aP k ≤ ∫ x in R, γ x := by
  have hU : MeasurableSet (⋃ k ∈ s, P k) := Finset.measurableSet_biUnion s hP
  have hUR : (⋃ k ∈ s, P k) ⊆ R := iUnion₂_subset hsub
  calc ∑ k ∈ s, cP k * aP k ≤ ∑ k ∈ s, ∫ x in P k, γ x := by
        refine Finset.sum_le_sum fun k hk => ?_
        calc cP k * aP k ≤ cP k * volume.real (P k) :=
              mul_le_mul_of_nonneg_left (ha k hk) (hc0 k hk)
          _ ≤ ∫ x in P k, γ x :=
              setIntegral_ge_of_const_le_real (hP k hk) (hfin k hk) (hγ k hk)
                (hint.mono_set (hsub k hk))
    _ = ∫ x in ⋃ k ∈ s, P k, γ x :=
        (integral_biUnion_finset s hP hdisj fun k hk => hint.mono_set (hsub k hk)).symm
    _ ≤ ∫ x in R, γ x :=
        setIntegral_mono_set hint ((ae_restrict_iff' hR).2 (ae_of_all _ hγ0))
          (Filter.Eventually.of_forall fun x hx => hUR hx)

/-! ### Theorem O9 for one sub-cell -/

/-- `ρ` of `Gap2` is nonnegative. -/
theorem rho_nonneg (r3 s φ : ℝ) (hr3 : 0 ≤ r3) : 0 ≤ rho r3 s φ := by
  unfold rho
  split_ifs with h
  · have : 0 ≤ r3 - s := by linarith [h.2.1]
    positivity
  · exact le_rfl

/-- **Theorem O9 (one sub-cell)**: the audited lower bound `L` of DESIGN Proposition 9, raised by
`(1/2) Corr D`, is still a lower bound of the exact value `cellVal κ c t C`. -/
theorem cellVal_ge_corrected {κ c t : ℝ} {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C)
    {L Corr D : ℝ} (Gt FarTab : ℝ × ℝ × ℝ → ℝ)
    (hL : L ≤ (1 / 2) * ∫ q in C, rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q))
    (hpt : ∀ q ∈ C,
      rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q + Corr) ≤ cellIntegrand κ c t q)
    (hCorr : 0 ≤ Corr) (hD : D ≤ ∫ q in C, rho q.1 q.2.1 q.2.2)
    (i1 : IntegrableOn (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q)) C)
    (i2 : IntegrableOn (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2) C)
    (i3 : IntegrableOn (cellIntegrand κ c t) C) :
    L + (1 / 2) * Corr * D ≤ cellVal κ c t C := by
  unfold cellVal
  have e : ∫ q in C, rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q + Corr) =
      (∫ q in C, rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q)) +
        Corr * ∫ q in C, rho q.1 q.2.1 q.2.2 := by
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul Corr)]
    congr 1; funext q; ring
  have hmono : ∫ q in C, rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q + Corr) ≤
      ∫ q in C, cellIntegrand κ c t q := by
    refine setIntegral_mono_on ?_ i3 hC hpt
    have : (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q + Corr)) =
        fun q => rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q) + Corr * rho q.1 q.2.1 q.2.2 := by
      funext q; ring
    rw [this]
    exact i1.add (i2.const_mul Corr)
  have h3 : Corr * D ≤ Corr * ∫ q in C, rho q.1 q.2.1 q.2.2 :=
    mul_le_mul_of_nonneg_left hD hCorr
  rw [e] at hmono
  nlinarith

/-- The pointwise hypothesis of `cellVal_ge_corrected` from its two parts: `ρ ≥ 0` and the
`p₁` average of `P(E₂E₃|F) + P(E₁E₂E₃|F) - farTerm` is at least `G - FarTab + Corr` (the `G` and
bonus lower bounds of DESIGN Proposition 9, and `E_{p₁} farTerm ≤ FarTab - Corr` from Lemma O2
and Proposition O8). -/
theorem cellIntegrand_ge {κ c t : ℝ} {q : ℝ × ℝ × ℝ} {G FT Corr : ℝ}
    (hρ : 0 ≤ rho q.1 q.2.1 q.2.2)
    (h : G - FT + Corr ≤ p1Avg (q.1 - q.2.1) fun p1 =>
      pE23 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) +
        pE123 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) -
        farTerm κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)) :
    rho q.1 q.2.1 q.2.2 * (G - FT + Corr) ≤ cellIntegrand κ c t q :=
  mul_le_mul_of_nonneg_left h hρ

/-- The entry `(C, L + Δ)` of the corrected sum (Theorem O9), from an audited entry and the
hypotheses of `cellVal_ge_corrected`, with `Δ ≤ (1/2) Corr D`. -/
def GapEntry2.corrected {κ c t : ℝ} (E : GapEntry2 κ c t) {L0 Corr D Δ : ℝ}
    (Gt FarTab : ℝ × ℝ × ℝ → ℝ) (hL0 : E.L = L0)
    (hL : L0 ≤ (1 / 2) * ∫ q in E.C, rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q))
    (hpt : ∀ q ∈ E.C,
      rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q + Corr) ≤ cellIntegrand κ c t q)
    (hCorr : 0 ≤ Corr) (hD : D ≤ ∫ q in E.C, rho q.1 q.2.1 q.2.2) (hΔ : Δ ≤ (1 / 2) * Corr * D)
    (i1 : IntegrableOn (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2 * (Gt q - FarTab q)) E.C)
    (i2 : IntegrableOn (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2) E.C)
    (i3 : IntegrableOn (cellIntegrand κ c t) E.C) : GapEntry2 κ c t where
  C := E.C
  L := L0 + Δ
  meas := E.meas
  L_le := by
    have := cellVal_ge_corrected E.meas Gt FarTab hL hpt hCorr hD i1 i2 i3
    linarith

/-- **Lemma D, third bound**: `|C| · m ≤ ∫_C ρ` when `m ≤ ρ` on `C` (`D⁻(C_k) = V · inf ρ`). -/
theorem dLow_le_setIntegral {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) (hfin : volume C ≠ ∞)
    {m : ℝ} (hm : ∀ q ∈ C, m ≤ rho q.1 q.2.1 q.2.2)
    (hint : IntegrableOn (fun q : ℝ × ℝ × ℝ => rho q.1 q.2.1 q.2.2) C) :
    m * volume.real C ≤ ∫ q in C, rho q.1 q.2.1 q.2.2 :=
  setIntegral_ge_of_const_le_real hC hfin hm hint

end

end TSPConstantL2.Overlap
