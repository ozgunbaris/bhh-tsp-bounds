/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Average
import TSPConstantL2.Overlap.HarrisLossBox

/-!
# Lemma O6 (mixing over the memberships of `p₁`) and Lemma O7 (the bound of one count state)

Statements O6 and O7 of `lean_lower2/PLAN.md` Section 3.3 (Lemmas O6 and O7 of
`gap2/overlap/DESIGN_OVERLAP.md`, Sections 4.9 and 4.10 of the proof note), algebraic part. The
geometric part of O7 (the exclusion of `R₂ ∪ R₃`) is `Overlap/Discs.lean`.

* `mixing_lemma` (Lemma O6): with weights `P(a, i) ≥ 0`, `π_i = P(0, i) + P(1, i)`, `∑ π_i = 1`,
  `0 ≤ π_i⁻ ≤ π_i`, `g_i⁻ ≤ P(1, i)/π_i ≤ g_i⁺` where `π_i > 0`, lower bounds `D⁻ ≤ D`, and
  `m_i = min_{g ∈ {g_i⁻, g_i⁺}} ((1 - g) D⁻_{0,i} + g D⁻_{1,i})`, every `mmin ≤ m_i` (for
  `π_i > 0`) gives `∑ P(a, i) D_{a,i} ≥ ∑ π_i⁻ m_i + (1 - ∑ π_i⁻) mmin`.
* `gLoOf`, `gHiOf` and `gLoOf_le`, `le_gHiOf`: the choice `g⁻ = min(1, f⁻/π⁺)`,
  `g⁺ = min(1, f⁺/π⁻)` (`0` if `f⁺ ≤ 0`, `1` if `π⁻ ≤ 0`) of `c_state`.
* `gammaLo` (`c_state` of `ovl_verified.py` in exact arithmetic) and `gammaLo_le` (Lemma O7):
  for one count state, `γ⁻ ≤ γ_cpl + γ_ovl = γ_x`, with `D⁻` from `DcovLo` (Corollary O3);
  `gamma_ge_min_states`: the minimum over a finite set of states that contains the true state is
  at most the value at the true state; `CertState`, `stateSet`, `mem_stateSet`: the state set
  allowed by certified entries.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-! ### Lemma O6 -/

/-- `min_{g ∈ {g⁻, g⁺}} ((1 - g) D₀ + g D₁)`. -/
def mixMin (glo ghi D0 D1 : ℝ) : ℝ := min ((1 - glo) * D0 + glo * D1) ((1 - ghi) * D0 + ghi * D1)

/-- The mixture is linear in `g`, so on `[g⁻, g⁺]` it is at least its smaller end value. -/
theorem mixMin_le {glo ghi g D0 D1 : ℝ} (h1 : glo ≤ g) (h2 : g ≤ ghi) :
    mixMin glo ghi D0 D1 ≤ (1 - g) * D0 + g * D1 := by
  unfold mixMin
  rcases le_total D0 D1 with h | h
  · refine (min_le_left _ _).trans ?_
    nlinarith
  · refine (min_le_right _ _).trans ?_
    nlinarith

theorem mixMin_nonneg {glo ghi D0 D1 : ℝ} (h0 : 0 ≤ glo) (h1 : ghi ≤ 1) (hg : glo ≤ ghi)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) : 0 ≤ mixMin glo ghi D0 D1 := by
  unfold mixMin
  refine le_min ?_ ?_
  · have : glo ≤ 1 := hg.trans h1
    nlinarith
  · have : 0 ≤ ghi := h0.trans hg
    nlinarith

/-- **Lemma O6 (mixing over the memberships of `p₁`).** -/
theorem mixing_lemma (P D Dlo : Bool → Pat → ℝ) (πlo glo ghi : Pat → ℝ) (mmin : ℝ)
    (hP : ∀ a i, 0 ≤ P a i) (hsum : ∑ i, (P false i + P true i) = 1)
    (hπlo0 : ∀ i, 0 ≤ πlo i) (hπlo : ∀ i, πlo i ≤ P false i + P true i)
    (hg : ∀ i, 0 < P false i + P true i →
      glo i ≤ P true i / (P false i + P true i) ∧ P true i / (P false i + P true i) ≤ ghi i)
    (hD : ∀ a i, Dlo a i ≤ D a i)
    (hm : ∀ i, 0 < P false i + P true i →
      mmin ≤ mixMin (glo i) (ghi i) (Dlo false i) (Dlo true i)) :
    ∑ i, πlo i * mixMin (glo i) (ghi i) (Dlo false i) (Dlo true i) + (1 - ∑ i, πlo i) * mmin ≤
      ∑ a, ∑ i, P a i * D a i := by
  set m : Pat → ℝ := fun i => mixMin (glo i) (ghi i) (Dlo false i) (Dlo true i) with hmdef
  set π : Pat → ℝ := fun i => P false i + P true i with hπ
  -- per pattern: `∑_a P(a, i) D_{a,i} ≥ π_i m_i`
  have hpat : ∀ i, π i * m i ≤ P false i * D false i + P true i * D true i := by
    intro i
    have h1 : P false i * Dlo false i + P true i * Dlo true i ≤
        P false i * D false i + P true i * D true i :=
      add_le_add (mul_le_mul_of_nonneg_left (hD false i) (hP false i))
        (mul_le_mul_of_nonneg_left (hD true i) (hP true i))
    refine le_trans ?_ h1
    rcases eq_or_lt_of_le (add_nonneg (hP false i) (hP true i)) with h0 | hpos
    · have e0 : P false i = 0 := by linarith [hP false i, hP true i]
      have e1 : P true i = 0 := by linarith [hP false i, hP true i]
      simp only [hπ, e0, e1, add_zero, zero_mul, mul_zero, le_refl]
    · obtain ⟨g1, g2⟩ := hg i hpos
      have hmix := mixMin_le (D0 := Dlo false i) (D1 := Dlo true i) g1 g2
      have hπpos : 0 < π i := hpos
      have key : π i * ((1 - P true i / π i) * Dlo false i + P true i / π i * Dlo true i) =
          P false i * Dlo false i + P true i * Dlo true i := by
        field_simp
        simp only [hπ]
        ring
      rw [← key]
      exact mul_le_mul_of_nonneg_left hmix hπpos.le
  have hsplit : ∑ i, π i * m i = ∑ i, πlo i * m i + ∑ i, (π i - πlo i) * m i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hrest : (1 - ∑ i, πlo i) * mmin ≤ ∑ i, (π i - πlo i) * m i := by
    have e : 1 - ∑ i, πlo i = ∑ i, (π i - πlo i) := by
      rw [Finset.sum_sub_distrib, ← hsum]
    rw [e, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases eq_or_lt_of_le (add_nonneg (hP false i) (hP true i)) with h0 | hpos
    · have : π i - πlo i = 0 := by
        have h1 := hπlo i; have h2 := hπlo0 i
        simp only [hπ] at h1 ⊢; linarith
      rw [this, zero_mul, zero_mul]
    · exact mul_le_mul_of_nonneg_left (hm i hpos) (sub_nonneg.2 (hπlo i))
  calc ∑ i, πlo i * m i + (1 - ∑ i, πlo i) * mmin
      ≤ ∑ i, πlo i * m i + ∑ i, (π i - πlo i) * m i := by linarith
    _ = ∑ i, π i * m i := hsplit.symm
    _ ≤ ∑ i, (P false i * D false i + P true i * D true i) := Finset.sum_le_sum fun i _ => hpat i
    _ = ∑ a, ∑ i, P a i * D a i := by
        rw [Fintype.sum_bool, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The bounds of `g_i = P(1, i)/π_i` used by `c_state` -/

/-- `g⁻ = min(1, f⁻/π⁺)`. -/
def gLoOf (fl πhi : ℝ) : ℝ := min 1 (fl / πhi)

/-- `g⁺ = 0` if `f⁺ ≤ 0`, `min(1, f⁺/π⁻)` if `π⁻ > 0`, else `1`. -/
def gHiOf (fu πlo : ℝ) : ℝ := if fu ≤ 0 then 0 else if 0 < πlo then min 1 (fu / πlo) else 1

theorem gLoOf_le {fl f π πhi : ℝ} (hfl : fl ≤ f) (hf0 : 0 ≤ f) (hπ : 0 < π) (hπhi : π ≤ πhi) :
    gLoOf fl πhi ≤ f / π := by
  unfold gLoOf
  refine (min_le_right _ _).trans ?_
  calc fl / πhi ≤ f / πhi := div_le_div_of_nonneg_right hfl (hπ.le.trans hπhi)
    _ ≤ f / π := div_le_div_of_nonneg_left hf0 hπ hπhi

theorem le_gHiOf {f fu π πlo : ℝ} (hf0 : 0 ≤ f) (hfu : f ≤ fu) (hfπ : f ≤ π) (hπ : 0 < π)
    (hπlo : πlo ≤ π) : f / π ≤ gHiOf fu πlo := by
  unfold gHiOf
  have h1 : f / π ≤ 1 := (div_le_one hπ).2 hfπ
  split_ifs with h0 hlo
  · have : f = 0 := le_antisymm (hfu.trans h0) hf0
    simp [this]
  · refine le_min h1 ?_
    calc f / π ≤ fu / π := div_le_div_of_nonneg_right hfu hπ.le
      _ ≤ fu / πlo := div_le_div_of_nonneg_left (hf0.trans hfu) hlo hπlo
  · exact h1

theorem gLoOf_nonneg {fl πhi : ℝ} (hfl : 0 ≤ fl) (hπ : 0 ≤ πhi) : 0 ≤ gLoOf fl πhi :=
  le_min zero_le_one (div_nonneg hfl hπ)

theorem gHiOf_le_one (fu πlo : ℝ) : gHiOf fu πlo ≤ 1 := by
  unfold gHiOf; split_ifs
  · exact zero_le_one
  · exact min_le_left _ _
  · exact le_rfl

/-! ### Lemma O7: the lower bound `γ⁻` of one count state -/

/-- `γ⁻(ς; Z, P)` for one count state `(k₀, m₂ᵉ, m₃ᵉ)`: the coupling part
`dQ⁻ [f₁₀⁻ v₁₀⁻ + f₀₁⁻ v₀₁⁻ + f₁₁⁻ (v₁₀ + v₀₁ + v₁₁)⁻]` plus the right side of Lemma O6 with
`D⁻_{a,i} = DcovLo` (Corollary O3); `c_state` of `ovl_verified.py` in exact arithmetic.
`B` encloses `(A, a₂, a₃, U)`, `fl` the `f_i`, `πlo` the `π_i`; `glo, ghi` bound `g_i` and `mmin`
the `m_i` (hypotheses of `gammaLo_le`). -/
def gammaLo (k0 m2e m3e : ℤ) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) (WT : ℕ) (fl πlo glo ghi : Pat → ℝ)
    (mmin : ℝ) : ℝ :=
  pLo B.Alo B.Ahi (2 - k0) *
      (fl (true, false) * v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
        fl (false, true) * v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
        fl (true, true) * (v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
          v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
          v11Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e)) +
    (∑ i, πlo i * mixMin (glo i) (ghi i)
      (DcovLo (2 - k0 - bitZ false) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 WT)
      (DcovLo (2 - k0 - bitZ true) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 WT) +
      (1 - ∑ i, πlo i) * mmin)

/-- **Lemma O7 (one count state)**: at every point of the box, with `0 ≤ ν ≤ σ`, weights `P(a, i)`
of the memberships of `p₁` and valid enclosures, `γ⁻ ≤ γ_cpl + γ_ovl`; by Lemma O2 the right side
is `L6_x - E_{p₁} Φ_{a,i}(ν) ≤ L6_x - E_{p₁} P(x bad, E₂, E₃ | F, x)`. -/
theorem gammaLo_le (k0 m2e m3e : ℤ) {B : MeanBox} {A a2 a3 U ν2 ν3 ν23 : ℝ≥0}
    (hB : B.Mem A a2 a3 U) (hA : ν2 + ν3 + ν23 ≤ A) (h2 : ν2 ≤ a2) (h3 : ν3 ≤ a3) (h23 : ν23 ≤ U)
    (WT : ℕ) (P : Bool → Pat → ℝ) (hP : ∀ a i, 0 ≤ P a i)
    (hsum : ∑ i, (P false i + P true i) = 1) {fl πlo glo ghi : Pat → ℝ} {mmin : ℝ}
    (hfl0 : ∀ i, 0 ≤ fl i) (hfl : ∀ i, fl i ≤ P true i)
    (hπlo0 : ∀ i, 0 ≤ πlo i) (hπlo : ∀ i, πlo i ≤ P false i + P true i)
    (hg : ∀ i, 0 < P false i + P true i →
      glo i ≤ P true i / (P false i + P true i) ∧ P true i / (P false i + P true i) ≤ ghi i)
    (hm : ∀ i, 0 < P false i + P true i → mmin ≤ mixMin (glo i) (ghi i)
      (DcovLo (2 - k0 - bitZ false) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 WT)
      (DcovLo (2 - k0 - bitZ true) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 WT)) :
    gammaLo k0 m2e m3e B ν2 ν3 ν23 WT fl πlo glo ghi mmin ≤
      gammaCpl k0 m2e m3e A a2 a3 U (P true) + gammaOvl k0 m2e m3e A a2 a3 U ν2 ν3 ν23 P := by
  obtain ⟨hA1, hA2, h21, h22, h31, h32, hU1, hU2⟩ := hB
  refine add_le_add ?_ ?_
  · -- the coupling part
    unfold gammaCpl
    have q := pLo_le hA1 hA2 (2 - k0)
    have a10 := v10Lo_le (bhi := B.a3hi) h21 h22 h31 hU1 hU2 m2e m3e
    have a01 := v01Lo_le (ahi := B.a2hi) h21 h31 h32 hU1 hU2 m2e m3e
    have a11 := v11Lo_le h21 h22 h31 h32 hU1 hU2 m2e m3e
    have p10 := v10Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
    have p01 := v01Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
    have p11 := v11Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
    refine mul_le_mul q ?_ ?_ (pmassZ_nonneg A _)
    · refine add_le_add (add_le_add ?_ ?_) ?_
      · exact mul_le_mul (hfl _) a10 p10 ((hfl0 _).trans (hfl _))
      · exact mul_le_mul (hfl _) a01 p01 ((hfl0 _).trans (hfl _))
      · exact mul_le_mul (hfl _) (add_le_add (add_le_add a10 a01) a11)
          (add_nonneg (add_nonneg p10 p01) p11) ((hfl0 _).trans (hfl _))
    · have := hfl0 (true, false); have := hfl0 (false, true); have := hfl0 (true, true)
      positivity
  · -- the overlap part: Lemma O6 with `D⁻ = DcovLo` (Corollary O3)
    have hmix := mixing_lemma P
      (fun a i => PhiAI k0 m2e m3e A a2 a3 U 0 0 0 a i - PhiAI k0 m2e m3e A a2 a3 U ν2 ν3 ν23 a i)
      (fun a i => DcovLo (2 - k0 - bitZ a) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 WT)
      πlo glo ghi mmin hP hsum hπlo0 hπlo hg (fun a i => harris_loss_box (2 - k0 - bitZ a)
        (m2e - bitZ i.1) (m3e - bitZ i.2) ⟨hA1, hA2, h21, h22, h31, h32, hU1, hU2⟩ hA h2 h3 h23 WT)
      hm
    exact hmix

/-! ### Count states -/

/-- A state vector `(1{o ∈ X}, 1{p₂ ∈ X}, 1{p₃ ∈ X}, e₂, e₃, 1{o ∈ B₂}, 1{p₃ ∈ B₂}, 1{o ∈ B₃},
1{p₂ ∈ B₃})`. -/
abbrev CountState := Fin 9 → Bool

/-- Certified entries: `some b` where an enclosure over `Z × P'` certifies the value `b`, `none`
where the entry is free. -/
abbrev CertState := Fin 9 → Option Bool

/-- The states allowed by the certified entries. -/
def stateSet (c : CertState) : Finset CountState :=
  Finset.univ.filter fun s => ∀ j b, c j = some b → s j = b

/-- The true state lies in the allowed set when every certified entry is correct. -/
theorem mem_stateSet {c : CertState} {s : CountState} (h : ∀ j b, c j = some b → s j = b) :
    s ∈ stateSet c :=
  Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩

/-- `k₀ = #({o, p₂, p₃} ∩ X)`. -/
def CountState.k0 (s : CountState) : ℤ := bitZ (s 0) + bitZ (s 1) + bitZ (s 2)

/-- `m₂ᵉ = 3 - k₂' - e₂` with `k₂' = #({o, p₃} ∩ B₂)`. -/
def CountState.m2e (s : CountState) : ℤ := 3 - (bitZ (s 5) + bitZ (s 6)) - bitZ (s 3)

/-- `m₃ᵉ = 3 - k₃' - e₃` with `k₃' = #({o, p₂} ∩ B₃)`. -/
def CountState.m3e (s : CountState) : ℤ := 3 - (bitZ (s 7) + bitZ (s 8)) - bitZ (s 4)

/-- **Lemma O7 (minimum over the states)**: if the true state lies in the finite set `S` and the
exact `γ_x` is at least `G s*` at the true state `s*`, it is at least the minimum of `G` over `S`. -/
theorem gamma_ge_min_states {S : Finset CountState} {s : CountState} (hs : s ∈ S)
    (G : CountState → ℝ) {γ : ℝ} (hγ : G s ≤ γ) : S.inf' ⟨s, hs⟩ G ≤ γ :=
  (Finset.inf'_le G hs).trans hγ

end

end TSPConstantL2.Overlap
