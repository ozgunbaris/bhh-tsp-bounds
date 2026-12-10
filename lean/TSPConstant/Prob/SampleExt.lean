/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstant.Prob.SampleExt.Kth
import TSPConstant.Prob.SampleExt.Degree
import TSPConstant.Prob.SampleExt.Group
import TSPConstant.Prob.SampleExt.Family

/-!
# The pathwise inequalities of milestones M2 to M4

Frozen statements (BLUEPRINT.md Sections 5.1 and 5.2), owned by WP-P2b.

* `pathwise_M2`: Lemma 8.1 (`lem:weighted`) with Lemma 8.5(c), from `tourLen_ge_B4` with `A = 0`;
* `pathwise_M3`: Lemma 8.19 (`lem:gaps`), from `tourLen_ge_B4` with `sampleA`;
* `pathwise_B5`: Lemma 8.48 (`lem:tourB5`), from `tourLen_ge_B5_sample` (S1:Sample.lean:247);
  the three proofs are those of `lean_work/design/verify_lean/StatementsCheck.lean:58-94`, with
  WP-P2a's `WP_P2a.pathwise_of_tourLen` (SC:28-48);
* `levels_le_half_sampleA`: Lemma 8.21(a), (b) (`lem:levels`) for a finite sample (AP:177-186).

The events `O_k`, `Q_k` (Definition 8.6 `def:terms`, `strictO`, `strictQ`), `E(a, b, c)`
(`strictE`), `Ecg` (the event `strictC` of WP-P2a for four points), the restriction lemma for groups
(`groupTerm_eq_of_strictC`) and the facts on `kth` (`d₁`, `d₂`), the gap term, the degree terms
and the group terms of a distance matrix are in the torus-free helper modules
`Prob/SampleExt/{Kth,Degree,Group,Family}`, which this module imports. This module states them for
the sample matrix `Dn x` (BLUEPRINT.md Section 4.1, row `Prob/SampleExt`): translation (`htrans`
of `le_liminf_tuples`), relabelling (`hperm`) and measurability (`hmeas`) of `kth`, the gaps,
`sampleA`, `gapSum`, `degSum`, `groupSum` and of the events. The value-based quantities (`kth`,
gaps, `sampleA`, `gapSum`) are relabelling-invariant for every sample; `degSum` and `groupSum`
only without ties, so the term packages use the strict events.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

variable {n : ℕ}

/-- BLUEPRINT.md Section 5.1, M2: Lemma 8.1 with `𝓕⁺`, from `tourLen_ge_B4` with `A = 0`. -/
theorem pathwise_M2 (hn : 5 ≤ n) {κ c : ℝ} (x : Fin n → Tor) :
    2 * κ * ∑ i, third (Dn x) i + famSum κ c (Dn x)
      ≤ Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n := by
  refine WP_P2a.pathwise_of_tourLen (by omega) x fun σ => ?_
  have h := tourLen_ge_B4 hn (Dn x) (Dn_symm x) σ (pot κ c (Dn x)) (sampleNear (Dn x))
    (fun _ => 0) (fun v a b _ _ _ => by
      have := gap_nonneg (Dn x) (pot κ c (Dn x)) v a
      have := gap_nonneg (Dn x) (pot κ c (Dn x)) v b
      linarith)
  simp only [Finset.sum_const_zero, mul_zero, add_zero] at h
  exact h

/-- BLUEPRINT.md Section 5.1, M3: Lemma 8.19, from `tourLen_ge_B4` with `sampleA`. -/
theorem pathwise_M3 (hn : 5 ≤ n) {κ c : ℝ} (x : Fin n → Tor) :
    2 * κ * ∑ i, third (Dn x) i + famSum κ c (Dn x) + (1 / 2) * gapSum κ c (Dn x)
      ≤ Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n := by
  have hpath := WP_P2a.pathwise_of_tourLen (κ := κ) (c := c)
    (F := famSum κ c (Dn x) + (1 / 2) * gapSum κ c (Dn x)) (by omega) x fun σ => by
      have h := tourLen_ge_B4 hn (Dn x) (Dn_symm x) σ (pot κ c (Dn x)) (sampleNear (Dn x))
        (sampleA (Dn x) (pot κ c (Dn x))) (sampleA_le (Dn x) (pot κ c (Dn x)))
      unfold famSum gapSum wPair
      linarith
  linarith

/-- **Pathwise inequality in nonnegative form** (Lemma 8.48): `tourLen_ge_B5_sample` for the
rescaled torus distance and an optimal tour, with `2 ∑ y = 2 κ ∑ d₃ + c n` moved so that every
term is nonnegative; this lets Stage 2 work with lower Lebesgue integrals and avoid measurability
of the rank-based families. -/
theorem pathwise_B5 (hn : 5 ≤ n) {κ c : ℝ} (x : Fin n → Tor) :
    2 * κ * ∑ i, third (Dn x) i + famSum κ c (Dn x) + groupSum κ c (Dn x) + degSum κ c (Dn x)
        + (1 / 2) * gapSum κ c (Dn x)
      ≤ Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n := by
  have hpath := WP_P2a.pathwise_of_tourLen (κ := κ) (c := c)
    (F := famSum κ c (Dn x) + groupSum κ c (Dn x) + degSum κ c (Dn x)
      + (1 / 2) * gapSum κ c (Dn x)) (by omega) x fun σ => by
      have h := tourLen_ge_B5_sample hn (Dn x) (Dn_symm x) σ (pot κ c (Dn x))
      unfold famSum groupSum degSum gapSum wPair
      linarith
  linarith

namespace WP_P2b

/-- Telescoping bound for Lemma 8.21(b): for a sequence `g` that is nondecreasing on `range m` from
the start value `0` and for `z ≥ 0`, the increments of `g` at the levels up to `z` sum to at most
`z`, and to at most the last level. -/
theorem sum_range_increments_le (g : ℕ → ℝ) {z : ℝ} (hz : 0 ≤ z) (m : ℕ)
    (hmono : ∀ k < m, (if k = 0 then 0 else g (k - 1)) ≤ g k) :
    ∑ k ∈ Finset.range m, (g k - (if k = 0 then 0 else g (k - 1))) *
        (if g k ≤ z then (1 : ℝ) else 0) ≤ z ∧
      ∑ k ∈ Finset.range m, (g k - (if k = 0 then 0 else g (k - 1))) *
        (if g k ≤ z then (1 : ℝ) else 0) ≤ (if m = 0 then 0 else g (m - 1)) := by
  induction m with
  | zero => simp [hz]
  | succ m ih =>
    obtain ⟨ih1, ih2⟩ := ih fun k hk => hmono k (by omega)
    have hm := hmono m (by omega)
    rw [Finset.sum_range_succ]
    simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    by_cases hgz : g m ≤ z
    · simp only [hgz, ↓reduceIte, mul_one]
      constructor <;> linarith
    · simp only [hgz, ↓reduceIte, mul_zero, add_zero]
      refine ⟨ih1, ?_⟩
      rcases Nat.eq_zero_or_pos m with h0 | hpos
      · subst h0
        simp only [↓reduceIte] at ih2 hm
        linarith
      · have hm0 : m ≠ 0 := by omega
        simp only [hm0, ↓reduceIte] at ih2 hm
        linarith

open Classical in
/-- One level of Lemma 8.21(b) (paper:2042-2046): for two different points `a`, `b` other than
`v`, `(1 - N_ξ/2)₊ ≤ (1{ξ ≤ z(v,a)} + 1{ξ ≤ z(v,b)})/2`, where `N_ξ` counts the other points
with gap below `ξ`. -/
theorem posPart_level_le (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) {v a b : Fin n} (ha : a ≠ v)
    (hb : b ≠ v) (hab : a ≠ b) (ξ : ℝ) :
    max (1 - ((Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ).card : ℝ) / 2) 0 ≤
      (1 / 2) * ((if ξ ≤ gap d y v a then (1 : ℝ) else 0) +
        (if ξ ≤ gap d y v b then (1 : ℝ) else 0)) := by
  set N := (Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ).card with hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hNa : ξ > gap d y v a → (1 : ℝ) ≤ N := by
    intro h
    have : ({a} : Finset (Fin n)) ⊆ Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ := by
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h⟩
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  have hNb : ξ > gap d y v b → (1 : ℝ) ≤ N := by
    intro h
    have : ({b} : Finset (Fin n)) ⊆ Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ := by
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, h⟩
    have := Finset.card_le_card this
    rw [Finset.card_singleton] at this
    exact_mod_cast this
  have hNab : ξ > gap d y v a → ξ > gap d y v b → (2 : ℝ) ≤ N := by
    intro h1 h2
    have : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ := by
      intro p hp
      rw [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, h1⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb, h2⟩
    have := Finset.card_le_card this
    rw [Finset.card_pair hab] at this
    exact_mod_cast this
  by_cases h1 : ξ ≤ gap d y v a <;> by_cases h2 : ξ ≤ gap d y v b
  · simp only [h1, h2, ↓reduceIte]
    rw [max_le_iff]
    constructor <;> linarith
  · simp only [h1, h2, ↓reduceIte]
    have := hNb (lt_of_not_ge h2)
    rw [max_le_iff]
    constructor <;> linarith
  · simp only [h1, h2, ↓reduceIte]
    have := hNa (lt_of_not_ge h1)
    rw [max_le_iff]
    constructor <;> linarith
  · simp only [h1, h2, ↓reduceIte]
    have := hNab (lt_of_not_ge h1) (lt_of_not_ge h2)
    rw [max_le_iff]
    constructor <;> linarith

/-- `sampleA d y v` is attained by a pair of different points other than `v`, for `n ≥ 3`: it is
the sum of the two smallest gaps at `v` (Lemma 8.21(a)). -/
theorem exists_sampleA_eq (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (v : Fin n) :
    ∃ a b : Fin n, a ≠ v ∧ b ≠ v ∧ a ≠ b ∧ sampleA d y v = gap d y v a + gap d y v b := by
  have hcard : 1 < (Finset.univ.erase v).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
    omega
  have hne : (Finset.univ.erase v).offDiag.Nonempty := by
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard
    exact ⟨(a, b), Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩⟩
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_inf' hne
    (fun p : Fin n × Fin n => gap d y v p.1 + gap d y v p.2)
  obtain ⟨hp1, hp2, hp12⟩ := Finset.mem_offDiag.mp hp
  refine ⟨p.1, p.2, (Finset.mem_erase.mp hp1).1, (Finset.mem_erase.mp hp2).1, hp12, ?_⟩
  unfold sampleA minOn
  simp only [hne, ↓reduceDIte]
  exact hpeq

end WP_P2b

open Classical in
/-- **Lemma 8.21(a), (b) for a finite sample**: with `N_ξ` the number of other points whose gap to
`v` is below `ξ`, `(1/2) A(v) ≥ ∑_j (ξ_j - ξ_{j-1}) (1 - N_{ξ_j}/2)₊` for levels
`0 < ξ 0 < ξ 1 < …`. Deterministic; it needs no assumption on ties. -/
theorem levels_le_half_sampleA (hn : 3 ≤ n) (d : Fin n → Fin n → ℝ) (y : Fin n → ℝ) (v : Fin n)
    {nlev : ℕ} (ξ : Fin nlev → ℝ) (hξ0 : ∀ j, 0 < ξ j) (hξ : StrictMono ξ) :
    ∑ j : Fin nlev, (ξ j - (if h : (j : ℕ) = 0 then 0 else ξ ⟨j - 1, by omega⟩)) *
        max (1 - ((Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ j).card : ℝ) / 2) 0
      ≤ (1 / 2) * sampleA d y v := by
  -- `A(v) = z(v, a) + z(v, b)`, and each level is bounded through `a` and `b`
  -- (`WP_P2b.posPart_level_le`); the increments up to a gap telescope (paper:2042-2046)
  obtain ⟨a, b, ha, hb, hab, hA⟩ := WP_P2b.exists_sampleA_eq hn d y v
  set g : ℕ → ℝ := fun k => if h : k < nlev then ξ ⟨k, h⟩ else 0 with hg
  have hgj : ∀ j : Fin nlev, g j = ξ j := fun j => by
    simp only [hg, j.isLt, ↓reduceDIte]
  have hprev : ∀ j : Fin nlev, (if h : (j : ℕ) = 0 then 0 else ξ ⟨j - 1, by omega⟩) =
      (if (j : ℕ) = 0 then 0 else g (j - 1)) := by
    intro j
    by_cases h : (j : ℕ) = 0
    · simp only [h, ↓reduceDIte, ↓reduceIte]
    · have hj : (j : ℕ) - 1 < nlev := by omega
      simp only [h, ↓reduceDIte, ↓reduceIte, hg, hj]
  have hmono : ∀ k < nlev, (if k = 0 then 0 else g (k - 1)) ≤ g k := by
    intro k hk
    by_cases h : k = 0
    · subst h
      have := hξ0 ⟨0, hk⟩
      simp only [↓reduceIte, hg, hk, ↓reduceDIte]
      exact this.le
    · have hk1 : k - 1 < nlev := by omega
      have hlt : ξ ⟨k - 1, hk1⟩ < ξ ⟨k, hk⟩ := hξ (Fin.mk_lt_mk.mpr (by omega))
      simp only [h, ↓reduceIte, hg, hk1, hk, ↓reduceDIte]
      exact hlt.le
  let F : ℝ → ℕ → ℝ := fun z k =>
    (g k - (if k = 0 then 0 else g (k - 1))) * (if g k ≤ z then (1 : ℝ) else 0)
  have hterm : ∀ j : Fin nlev, (ξ j - (if h : (j : ℕ) = 0 then 0 else ξ ⟨j - 1, by omega⟩)) *
      max (1 - ((Finset.univ.filter fun p => p ≠ v ∧ gap d y v p < ξ j).card : ℝ) / 2) 0 ≤
      (1 / 2) * F (gap d y v a) j + (1 / 2) * F (gap d y v b) j := by
    intro j
    have hΔ : 0 ≤ ξ j - (if (j : ℕ) = 0 then 0 else g (j - 1)) := by
      have := hmono j j.isLt
      rw [hgj j] at this
      linarith
    have hlev := WP_P2b.posPart_level_le d y ha hb hab (ξ j)
    simp only [F, hprev j, hgj j]
    calc _ ≤ (ξ j - (if (j : ℕ) = 0 then 0 else g (j - 1))) *
          ((1 / 2) * ((if ξ j ≤ gap d y v a then (1 : ℝ) else 0) +
            (if ξ j ≤ gap d y v b then (1 : ℝ) else 0))) := mul_le_mul_of_nonneg_left hlev hΔ
      _ = _ := by ring
  have hsum : ∑ j : Fin nlev, ((1 / 2) * F (gap d y v a) j + (1 / 2) * F (gap d y v b) j) =
      ∑ k ∈ Finset.range nlev, ((1 / 2) * F (gap d y v a) k + (1 / 2) * F (gap d y v b) k) :=
    Fin.sum_univ_eq_sum_range (fun k => (1 / 2) * F (gap d y v a) k + (1 / 2) * F (gap d y v b) k)
      nlev
  have h1 := (WP_P2b.sum_range_increments_le g (gap_nonneg d y v a) nlev hmono).1
  have h2 := (WP_P2b.sum_range_increments_le g (gap_nonneg d y v b) nlev hmono).1
  calc _ ≤ ∑ j : Fin nlev, ((1 / 2) * F (gap d y v a) j + (1 / 2) * F (gap d y v b) j) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (1 / 2) * ∑ k ∈ Finset.range nlev, F (gap d y v a) k +
          (1 / 2) * ∑ k ∈ Finset.range nlev, F (gap d y v b) k := by
        rw [hsum, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ (1 / 2) * gap d y v a + (1 / 2) * gap d y v b := by
        simp only [F]
        linarith
    _ = (1 / 2) * sampleA d y v := by
        rw [hA]
        ring

/-! ### `kth` of the sample (`d₁`, `d₂`, `d₃`) -/

/-- `kth` of the sample is nonnegative. -/
theorem kth_Dn_nonneg (x : Fin n → Tor) (k : ℕ) (i : Fin n) : 0 ≤ kth (Dn x) k i :=
  kth_nonneg (Dn_nonneg x) k i

/-- `kth` of the sample is invariant under a common translation. -/
theorem kth_Dn_add_const (x : Fin n → Tor) (a : Tor) (k : ℕ) (i : Fin n) :
    kth (Dn fun j => x j + a) k i = kth (Dn x) k i := by
  rw [Dn_add_const]

/-- `kth` of the relabelled sample, for every sample. -/
theorem kth_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (k : ℕ) (i : Fin n) :
    kth (Dn (x ∘ σ)) k i = kth (Dn x) k (σ i) :=
  kth_comp_perm (Dn x) σ k i

/-- `kth` of a point is a measurable function of the sample. -/
theorem measurable_kth_Dn (k : ℕ) (i : Fin n) :
    Measurable fun x : Fin n → Tor => kth (Dn x) k i :=
  (measurable_kth k i).comp measurable_Dn

/-- `kth` at `i` grows by at most `ε` when every distance from `i` grows by at most `ε`, for
`1 ≤ k < n`: the form of `d₃(v) ≤ d₃(u) + |v - u|` that the ray coupling of the gap term uses
(`arch_probability.md` Section 5.7, paper:2096). -/
theorem kth_le_kth_add {k : ℕ} (hk : 1 ≤ k) (hkn : k < n) {d d' : Fin n → Fin n → ℝ} {i : Fin n}
    {ε : ℝ} (h : ∀ p, p ≠ i → d i p ≤ d' i p + ε) : kth d k i ≤ kth d' k i + ε := by
  rw [kth_le_iff hk hkn]
  have h' := (kth_le_iff hk hkn d' i (kth d' k i)).mp le_rfl
  refine h'.trans (Finset.card_le_card fun p hp => ?_)
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, (h p (Finset.ne_of_mem_erase hp.1)).trans (by linarith [hp.2])⟩

/-! ### The gap term of the sample -/

/-- The gaps of the relabelled sample, for every sample. -/
theorem gap_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    gap (Dn (x ∘ σ)) (pot κ c (Dn (x ∘ σ))) i j = gap (Dn x) (pot κ c (Dn x)) (σ i) (σ j) :=
  gap_pot_comp_perm κ c (Dn x) σ i j

/-- `A(v)` of the relabelled sample, for every sample. -/
theorem sampleA_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (v : Fin n) :
    sampleA (Dn (x ∘ σ)) (pot κ c (Dn (x ∘ σ))) v = sampleA (Dn x) (pot κ c (Dn x)) (σ v) :=
  sampleA_pot_comp_perm κ c (Dn x) σ v

/-- The gap term of the relabelled sample, for every sample. -/
theorem gapSum_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) :
    gapSum κ c (Dn (x ∘ σ)) = gapSum κ c (Dn x) :=
  gapSum_comp_perm κ c (Dn x) σ

/-- The gaps of the sample are invariant under a common translation. -/
theorem gap_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) (i j : Fin n) :
    gap (Dn fun k => x k + a) (pot κ c (Dn fun k => x k + a)) i j =
      gap (Dn x) (pot κ c (Dn x)) i j := by
  rw [Dn_add_const]

/-- `A(v)` of the sample is invariant under a common translation. -/
theorem sampleA_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) (v : Fin n) :
    sampleA (Dn fun k => x k + a) (pot κ c (Dn fun k => x k + a)) v =
      sampleA (Dn x) (pot κ c (Dn x)) v := by
  rw [Dn_add_const]

/-- The gap term of the sample is invariant under a common translation. -/
theorem gapSum_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) :
    gapSum κ c (Dn fun i => x i + a) = gapSum κ c (Dn x) := by
  rw [Dn_add_const]

/-- A gap is a measurable function of the sample. -/
theorem measurable_gap_Dn (κ c : ℝ) (i j : Fin n) :
    Measurable fun x : Fin n → Tor => gap (Dn x) (pot κ c (Dn x)) i j :=
  (measurable_gap_pot κ c i j).comp measurable_Dn

/-- `A(v)` is a measurable function of the sample. -/
theorem measurable_sampleA_Dn (κ c : ℝ) (v : Fin n) :
    Measurable fun x : Fin n → Tor => sampleA (Dn x) (pot κ c (Dn x)) v :=
  (measurable_sampleA_pot κ c v).comp measurable_Dn

/-- The gap term is a measurable function of the sample. -/
theorem measurable_gapSum_Dn (κ c : ℝ) :
    Measurable fun x : Fin n → Tor => gapSum κ c (Dn x) :=
  (measurable_gapSum κ c).comp measurable_Dn

/-! ### The degree terms of the sample -/

/-- The degree terms of the sample are invariant under a common translation. -/
theorem degSum_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) :
    degSum κ c (Dn fun i => x i + a) = degSum κ c (Dn x) := by
  rw [Dn_add_const]

/-- The degree terms of the relabelled sample, for a sample without ties. -/
theorem degSum_Dn_comp_perm (κ c : ℝ) {x : Fin n → Tor}
    (hx : ∀ i a b, a ≠ i → b ≠ i → a ≠ b → Dn x i a ≠ Dn x i b) (σ : Equiv.Perm (Fin n)) :
    degSum κ c (Dn (x ∘ σ)) = degSum κ c (Dn x) :=
  degSum_comp_perm κ c hx σ

/-- The degree term of a point is a measurable function of the sample. -/
theorem measurable_degTerm_Dn (κ c : ℝ) (u : Fin n) :
    Measurable fun x : Fin n → Tor => (sampleNear (Dn x)).degTerm (wPair κ c (Dn x)) u :=
  (measurable_degTerm κ c u).comp measurable_Dn

/-- `degTermOn` with a fixed set is a measurable function of the sample. -/
theorem measurable_degTermOn_Dn (κ c : ℝ) (u : Fin n) (P : Finset (Fin n)) :
    Measurable fun x : Fin n → Tor => degTermOn (wPair κ c (Dn x)) u P :=
  (measurable_degTermOn κ c u P).comp measurable_Dn

/-- The sum of the degree terms is a measurable function of the sample. -/
theorem measurable_degSum_Dn (κ c : ℝ) :
    Measurable fun x : Fin n → Tor => degSum κ c (Dn x) :=
  (measurable_degSum κ c).comp measurable_Dn

/-- The event `E(a, b, c)` of the relabelled sample is the event of the images. -/
theorem strictE_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (u a b c : Fin n) :
    strictE (Dn (x ∘ σ)) u a b c ↔ strictE (Dn x) (σ u) (σ a) (σ b) (σ c) :=
  strictE_comp_perm (Dn x) σ u a b c

/-- The event `E(a, b, c)` is a measurable set of samples. -/
theorem measurableSet_strictE_Dn (u a b c : Fin n) :
    MeasurableSet {x : Fin n → Tor | strictE (Dn x) u a b c} :=
  measurable_Dn (measurableSet_strictE u a b c)

/-! ### The group terms of the sample -/

/-- The group terms of the sample are nonnegative. -/
theorem groupSum_Dn_nonneg (κ c : ℝ) (x : Fin n → Tor) : 0 ≤ groupSum κ c (Dn x) :=
  groupSum_nonneg κ c (Dn_symm x)

/-- The group terms of the sample are invariant under a common translation. -/
theorem groupSum_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) :
    groupSum κ c (Dn fun i => x i + a) = groupSum κ c (Dn x) := by
  rw [Dn_add_const]

/-- The group terms of the relabelled sample, for a sample without ties. -/
theorem groupSum_Dn_comp_perm (κ c : ℝ) {x : Fin n → Tor}
    (hx : ∀ i a b, a ≠ i → b ≠ i → a ≠ b → Dn x i a ≠ Dn x i b) (σ : Equiv.Perm (Fin n)) :
    groupSum κ c (Dn (x ∘ σ)) = groupSum κ c (Dn x) :=
  groupSum_comp_perm κ c hx σ

/-- The group term of a fixed set is a measurable function of the sample. -/
theorem measurable_groupTerm_Dn (κ c : ℝ) (G : Finset (Fin n)) :
    Measurable fun x : Fin n → Tor => groupTerm κ c (Dn x) G :=
  (measurable_groupTerm κ c G).comp measurable_Dn

/-- The sum of the group terms is a measurable function of the sample. -/
theorem measurable_groupSum_Dn (κ c : ℝ) :
    Measurable fun x : Fin n → Tor => groupSum κ c (Dn x) :=
  (measurable_groupSum κ c).comp measurable_Dn

/-- The event `Ecg` (`strictC`) of the relabelled sample is the event of the image set. -/
theorem strictC_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    strictC (Dn (x ∘ σ)) S ↔ strictC (Dn x) (S.map σ.toEmbedding) :=
  strictC_comp_perm (Dn x) σ S

/-- The matrix of the distances among the points `t` of the sample is a measurable function of
the sample. -/
theorem measurable_Dn_restrict {m : ℕ} (t : Fin m ↪ Fin n) :
    Measurable fun x : Fin n → Tor => fun i j : Fin m => Dn x (t i) (t j) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_iff.mpr fun _ => measurable_Dn_apply _ _

/-- `groupTerm` of the matrix of the points `t` of the sample (on the event `Ecg` the group term of
these points, `groupTerm_eq_of_strictC`) is a measurable function of the sample. -/
theorem measurable_groupTerm_restrict_Dn (κ c : ℝ) {m : ℕ} (t : Fin m ↪ Fin n) :
    Measurable fun x : Fin n → Tor => groupTerm κ c (fun i j => Dn x (t i) (t j)) Finset.univ :=
  (measurable_groupTerm κ c Finset.univ).comp (measurable_Dn_restrict t)

/-! ### The events `O_k`, `Q_k` of the sample -/

/-- Strict closedness in the relabelled sample. -/
theorem strictVertex_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) (v : Fin n) :
    strictVertex (Dn (x ∘ σ)) S v ↔ strictVertex (Dn x) (S.map σ.toEmbedding) (σ v) :=
  strictVertex_comp_perm (Dn x) σ S v

/-- The event `O_k` of the relabelled sample. -/
theorem strictO_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (q : Fin n) : strictO (Dn (x ∘ σ)) S q ↔ strictO (Dn x) (S.map σ.toEmbedding) (σ q) :=
  strictO_comp_perm (Dn x) σ S q

/-- The event `Q_k` of the relabelled sample. -/
theorem strictQ_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (q : Fin n) : strictQ (Dn (x ∘ σ)) S q ↔ strictQ (Dn x) (S.map σ.toEmbedding) (σ q) :=
  strictQ_comp_perm (Dn x) σ S q

/-- Strict closedness is a measurable set of samples. -/
theorem measurableSet_strictVertex_Dn (S : Finset (Fin n)) (v : Fin n) :
    MeasurableSet {x : Fin n → Tor | strictVertex (Dn x) S v} :=
  measurable_Dn (measurableSet_strictVertex S v)

/-- The event `O_k` is a measurable set of samples. -/
theorem measurableSet_strictO_Dn (S : Finset (Fin n)) (q : Fin n) :
    MeasurableSet {x : Fin n → Tor | strictO (Dn x) S q} :=
  measurable_Dn (measurableSet_strictO S q)

/-- The event `Q_k` is a measurable set of samples. -/
theorem measurableSet_strictQ_Dn (S : Finset (Fin n)) (q : Fin n) :
    MeasurableSet {x : Fin n → Tor | strictQ (Dn x) S q} :=
  measurable_Dn (measurableSet_strictQ S q)

end TSPConstant
