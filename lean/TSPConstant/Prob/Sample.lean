/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Torus
import TSPConstant.Limit.Sample
import TSPConstant.Prob.Sample.Matrix

/-!
# The sample on the torus and the pathwise inequality of milestone M1

Frozen definitions and statements (BLUEPRINT.md Sections 5.1, 5.2 and 5.4), owned by WP-P2a.

* `Dn`: the rescaled distance matrix `√n · torDist` of a sample (AP:45-47).
* `perPoint`: the mean per point of a nonnegative sample functional as a lower Lebesgue integral
  (AP:888-889), the form of every per-term limit of `Terms/*`.
* `pathwise_M1`: Theorem 4.1 Step 1 (`thm:bound`) in nonnegative form, from
  `tourLen_ge_closedTriples` (proof copied from
  `lean_work/design/verify_lean/StatementsCheck.lean:16-55`).
* `nearest_eq_of_strict`: the strict-event lemma (AP:120-157, with its proof).
* `closed_of_strict`: Lemma 2.3(b) (`lem:closed`) on the event `C`, in the `minOn` form of FX:200
  (BLUEPRINT.md Section 1.4, item 6).
* `posPart_add_eq`: the identity behind (5.3) (paper:632).

Further results for the term packages (not frozen), each stated for the sample matrix `Dn x`:

* entries of `Dn`: `Dn_apply`, `Dn_symm`, `Dn_self`, `Dn_nonneg`, `Dn_triangle`,
  `Dn_le_sqrt_half`; signs: `third_Dn_nonneg`, `closedSum_nonneg`, `famSum_nonneg`,
  `pairSum_wPair_nonneg`; `sum_strict_le_closedSum` and `sum_strictC_le_closedSum`, the bound of
  the closed term by the event `C`;
* translation (`htrans` of `le_liminf_tuples`): `Dn_add_const` and its consequences;
* relabelling (`hperm`): `Dn_comp_perm`, `third_Dn_comp_perm`, `pot_Dn_comp_perm`,
  `wPair_Dn_comp_perm`, `minExcess_Dn_comp_perm`, `pairSum_wPair_Dn_comp_perm`; the rank-based
  sums `closedSum_Dn_comp_perm`, `famSum_Dn_comp_perm` need a sample without ties;
* measurability (`hmeas`, Fatou's lemma, dominated convergence): `measurable_Dn` and the forms
  `measurable_third_Dn` to `measurableSet_strictC_Dn`.

The relabelling and measurability facts for an arbitrary distance matrix (`third_comp_perm`,
`strict_comp_perm`, `closedSum_comp_perm`, `measurable_third`, `measurableSet_strict` and the
others) and the named event `strictC` are in the helper module `Prob/Sample/Matrix`, which imports
only `Limit/Sample`, so that the torus-free `Limit/GroupFacts` can use them. This module imports
it, so every importer of `Prob/Sample` sees them.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

/-- The rescaled distance matrix of a sample: the rescaled torus has area `n`. -/
def Dn {n : ℕ} (x : Fin n → Tor) : Fin n → Fin n → ℝ :=
  fun i j => Real.sqrt n * torDist (x i) (x j)

/-- Mean of a nonnegative sample functional per point, as a lower integral. -/
def perPoint (n : ℕ) (F : (Fin n → Tor) → ℝ) : ℝ≥0∞ :=
  (∫⁻ x, ENNReal.ofReal (F x) ∂torPi n) / n

variable {n : ℕ}

/-! ### Entries of `Dn` -/

/-- The entries of `Dn`: the torus distance rescaled by `√n`. -/
theorem Dn_apply (x : Fin n → Tor) (i j : Fin n) :
    Dn x i j = Real.sqrt n * torDist (x i) (x j) := rfl

/-- `Dn` is symmetric. -/
theorem Dn_symm (x : Fin n → Tor) (i j : Fin n) : Dn x i j = Dn x j i := by
  rw [Dn_apply, Dn_apply, torDist_comm]

/-- `Dn` vanishes on the diagonal. -/
theorem Dn_self (x : Fin n → Tor) (i : Fin n) : Dn x i i = 0 := by
  rw [Dn_apply, torDist_self, mul_zero]

/-- The entries of `Dn` are nonnegative. -/
theorem Dn_nonneg (x : Fin n → Tor) (i j : Fin n) : 0 ≤ Dn x i j :=
  mul_nonneg (Real.sqrt_nonneg _) (torDist_nonneg _ _)

/-- `Dn` satisfies the triangle inequality (`torDist_triangle`, used by the gap term,
paper:2096). -/
theorem Dn_triangle (x : Fin n → Tor) (i j k : Fin n) : Dn x i k ≤ Dn x i j + Dn x j k := by
  simp only [Dn_apply]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (torDist_triangle _ _ _) (Real.sqrt_nonneg _)

/-- Every entry of `Dn` is at most `√(n/2)`, the rescaled half diagonal of the torus (the uniform
bound of `arch_probability.md` Section 1.3). -/
theorem Dn_le_sqrt_half (x : Fin n → Tor) (i j : Fin n) : Dn x i j ≤ Real.sqrt (n / 2) := by
  rw [Dn_apply, div_eq_mul_one_div, Real.sqrt_mul (Nat.cast_nonneg n)]
  exact mul_le_mul_of_nonneg_left (torDist_le_sqrt_half _ _) (Real.sqrt_nonneg _)

/-! ### The pathwise inequality of milestone M1 -/

namespace WP_P2a

/-- The sum of the potentials `y = κ d₃ + c/2` (paper:421). -/
theorem sum_pot (κ c : ℝ) (d : Fin n → Fin n → ℝ) :
    ∑ u, pot κ c d u = κ * ∑ i, third d i + c / 2 * n := by
  simp only [pot, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The common step of the pathwise inequalities (SC:28-48): a lower bound of `tourLen (Dn x) σ`
for every tour `σ` gives the nonnegative form with `√n · torTourLength`. WP-P2b can use it for
`pathwise_M2`, `pathwise_M3` and `pathwise_B5`. -/
theorem pathwise_of_tourLen (hn : 1 ≤ n) {κ c F : ℝ} (x : Fin n → Tor)
    (h : ∀ σ : Equiv.Perm (Fin n),
      2 * ∑ u, pot κ c (Dn x) u - pairSum (wPair κ c (Dn x)) + F ≤ tourLen (Dn x) σ) :
    2 * κ * ∑ i, third (Dn x) i + F
      ≤ Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n := by
  have hpos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n))
  have hp := sum_pot κ c (Dn x)
  have hσ : ∀ σ : Equiv.Perm (Fin n),
      (2 * κ * ∑ i, third (Dn x) i + F - pairSum (wPair κ c (Dn x)) + c * n) / Real.sqrt n ≤
        ∑ i, torDist (x (σ i)) (x (σ (finRotate n i))) := by
    intro σ
    have h1 := h σ
    have heq : tourLen (Dn x) σ =
        Real.sqrt n * ∑ i, torDist (x (σ i)) (x (σ (finRotate n i))) := by
      simp only [tourLen, Dn, Finset.mul_sum]
    rw [div_le_iff₀ hpos]
    nlinarith [h1, heq, hp]
  have hinf := le_ciInf hσ
  rw [div_le_iff₀ hpos] at hinf
  unfold torTourLength
  nlinarith [hinf]

end WP_P2a

/-- BLUEPRINT.md Section 5.1, M1: Theorem 4.1 Step 1 (`thm:bound`) in nonnegative form, from
`tourLen_ge_closedTriples` (S1:Combined.lean:219). -/
theorem pathwise_M1 (hn : 4 ≤ n) {κ c : ℝ} (x : Fin n → Tor) :
    2 * κ * ∑ i, third (Dn x) i + closedSum κ c (Dn x)
      ≤ Real.sqrt n * torTourLength x + pairSum (wPair κ c (Dn x)) + (-c) * n :=
  WP_P2a.pathwise_of_tourLen (by omega) x fun σ =>
    tourLen_ge_closedTriples hn (Dn x) (Dn_symm x) σ (pot κ c (Dn x)) (sampleNear (Dn x))

/-- **Strict-event lemma**: if a set `P` of `k` other points is strictly nearer to `x` than every
point outside `P ∪ {x}`, the rank-based `nearest d k x` is `P`, whatever the ties inside `P`. -/
theorem nearest_eq_of_strict {d : Fin n → Fin n → ℝ} {x : Fin n} {P : Finset (Fin n)} {k : ℕ}
    (hxP : x ∉ P) (hk : P.card = k)
    (hstrict : ∀ p ∈ P, ∀ q, q ∉ P → q ≠ x → d x p < d x q) : nearest d k x = P := by
  ext p
  rw [mem_nearest]
  constructor
  · rintro ⟨hpx, hrank⟩
    by_contra hpP
    have hsub : P ⊆ (Finset.univ.erase x).filter fun q => Before d x q p := by
      intro q hq
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_erase.mpr ⟨fun h => hxP (h ▸ hq), Finset.mem_univ q⟩,
          Or.inl (hstrict q hq p hpP hpx)⟩
    have := Finset.card_le_card hsub
    unfold rank at hrank
    omega
  · intro hpP
    refine ⟨fun h => hxP (h ▸ hpP), ?_⟩
    have hsub : ((Finset.univ.erase x).filter fun q => Before d x q p) ⊆ P.erase p := by
      intro q hq
      rw [Finset.mem_filter, Finset.mem_erase] at hq
      obtain ⟨⟨hqx, -⟩, hb⟩ := hq
      by_cases hqP : q ∈ P
      · refine Finset.mem_erase.mpr ⟨?_, hqP⟩
        rintro rfl
        exact before_irrefl d x q hb
      · exfalso
        have h1 := hstrict p hpP q hqP hqx
        rcases hb with hb | ⟨hb, -⟩
        · linarith
        · linarith
    have h2 := Finset.card_le_card hsub
    have h3 : 0 < P.card := Finset.card_pos.mpr ⟨p, hpP⟩
    rw [Finset.card_erase_of_mem hpP] at h2
    unfold rank
    omega

namespace WP_P2a

/-- On the event `C` of a triple `S`, the two nearest points of a vertex are the other two
vertices (`nearest_eq_of_strict` with `P = S \ {v}`). -/
theorem nearest_two_eq_of_strict {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)} (hS : S.card = 3)
    (hstrict : ∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d v u < d v q) {v : Fin n} (hv : v ∈ S) :
    nearest d 2 v = S.erase v :=
  nearest_eq_of_strict (Finset.notMem_erase v S) (by rw [Finset.card_erase_of_mem hv, hS])
    fun p hp q hq hqv => hstrict v hv p (Finset.mem_of_mem_erase hp) (Finset.ne_of_mem_erase hp)
      q fun hqS => hq (Finset.mem_erase.mpr ⟨hqv, hqS⟩)

end WP_P2a

/-- On the event `C` of a triple (every outside point strictly farther from each vertex than both
sides at that vertex), the triple is closed for `sampleNear` and `d₃` at a vertex is its distance
to the nearest outside point (Definition 2.2(d), (e), paper:423-424; Lemma 2.3(b), paper:436);
`minOn` of Stage 1 (S1:Joint.lean:34) replaces the `Finset.inf'` of AP:166, whose nonemptiness
proof was a `sorry` inside the statement. The hypothesis `hstrict` is `strictC d S`
(`Prob/Sample/Matrix`), so a proof of `strictC d S` can be passed for it. -/
theorem closed_of_strict (hn : 4 ≤ n) {d : Fin n → Fin n → ℝ} {S : Finset (Fin n)}
    (hS : S.card = 3)
    (hstrict : ∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d v u < d v q) :
    S ∈ (sampleNear d).closedTriples ∧
      ∀ v ∈ S, third d v = minOn (Finset.univ.filter fun q => q ∉ S) (d v) := by
  refine ⟨NearData.mem_closedTriples.mpr ⟨hS, fun v hv => ?_⟩, fun v hv => ?_⟩
  · change S = insert v (nearest d 2 v)
    rw [WP_P2a.nearest_two_eq_of_strict hS hstrict hv, Finset.insert_erase hv]
  · set T := Finset.univ.filter fun q => q ∉ S with hT
    -- the outside points form a nonempty set, since `n ≥ 4 > 3 = #S`
    have hTne : T.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hne
      have hsub : (Finset.univ : Finset (Fin n)) ⊆ S := fun q _ => by
        by_contra hq
        exact hne (Finset.mem_univ q) hq
      have := Finset.card_le_card hsub
      rw [Finset.card_univ, Fintype.card_fin] at this
      omega
    have hmin : minOn T (d v) = T.inf' hTne (d v) := by
      unfold minOn
      simp only [hTne, ↓reduceDIte]
    obtain ⟨q₀, hq₀T, hq₀⟩ := Finset.exists_mem_eq_inf' hTne (d v)
    have hq₀S : q₀ ∉ S := (Finset.mem_filter.mp hq₀T).2
    have hq₀v : q₀ ≠ v := fun h => hq₀S (h ▸ hv)
    apply le_antisymm
    · -- the two other vertices and the nearest outside point lie within `t_v`
      rw [third_le_iff hn, hmin, hq₀]
      have hsub : insert q₀ (S.erase v) ⊆
          (Finset.univ.erase v).filter fun p => d v p ≤ d v q₀ := by
        intro p hp
        rw [Finset.mem_insert] at hp
        rcases hp with rfl | hp
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hq₀v, Finset.mem_univ _⟩, le_rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hp,
            Finset.mem_univ _⟩, (hstrict v hv p (Finset.mem_of_mem_erase hp)
              (Finset.ne_of_mem_erase hp) q₀ hq₀S).le⟩
      have hcard : (insert q₀ (S.erase v)).card = 3 := by
        rw [Finset.card_insert_of_notMem (fun h => hq₀S (Finset.mem_of_mem_erase h)),
          Finset.card_erase_of_mem hv, hS]
      have := Finset.card_le_card hsub
      omega
    · -- the three nearest points of `v` contain an outside point
      have h3 := card_nearest d (k := 3) (by omega) v
      have h2 : (S.erase v).card = 2 := by rw [Finset.card_erase_of_mem hv, hS]
      obtain ⟨q, hq3, hqS⟩ : ∃ q ∈ nearest d 3 v, q ∉ S.erase v := by
        by_contra hall
        push Not at hall
        have := Finset.card_le_card (show nearest d 3 v ⊆ S.erase v from hall)
        omega
      have hqv := (mem_nearest.mp hq3).1
      have hqT : q ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun h => hqS (Finset.mem_erase.mpr ⟨hqv, h⟩)⟩
      exact (minOn_le hqT).trans (le_third hq3)

/-- **Pathwise lower bound of the closed term by the event `C`** (`arch_probability.md` Section
5.4, Lemma 2.3): the triple terms of the three-point sets on the event `C` (every outside point
strictly farther from each vertex than the other two vertices) sum to at most `closedSum`, because
such sets are closed triples (`closed_of_strict`) and the triple terms are nonnegative. -/
theorem sum_strict_le_closedSum (hn : 4 ≤ n) (κ c : ℝ) (d : Fin n → Fin n → ℝ) :
    ∑ S ∈ (Finset.univ.powersetCard 3).filter (fun S : Finset (Fin n) =>
        ∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → d v u < d v q),
      minExcess d (pot κ c d) S ≤ closedSum κ c d := by
  unfold closedSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_)
    fun S _ _ => minExcess_nonneg _ _ _
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  exact (closed_of_strict hn hS.1.2 hS.2).1

/-- `sum_strict_le_closedSum` with the named event `strictC`: the triple terms of the three-point
sets on the event `C` sum to at most `closedSum`. -/
theorem sum_strictC_le_closedSum (hn : 4 ≤ n) (κ c : ℝ) (d : Fin n → Fin n → ℝ) :
    ∑ S ∈ (Finset.univ.powersetCard 3).filter (fun S : Finset (Fin n) => strictC d S),
      minExcess d (pot κ c d) S ≤ closedSum κ c d := by
  unfold closedSum
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS => ?_)
    fun S _ _ => minExcess_nonneg _ _ _
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hS
  exact (closed_of_strict hn hS.1.2 hS.2).1

/-- The identity behind (5.3) (paper:632): for `V, V' ≥ 0` and `a > 0`,
`(V + V' - a)₊ = (V - a)₊ + (V' - a)₊ + ∫₀^a 1{V > s} 1{V' > a - s} ds`. -/
theorem posPart_add_eq {V V' a : ℝ} (hV : 0 ≤ V) (hV' : 0 ≤ V') (ha : 0 < a) :
    max (V + V' - a) 0 = max (V - a) 0 + max (V' - a) 0 +
      ∫ s in (0 : ℝ)..a,
        (if s < V then (1 : ℝ) else 0) * (if a - s < V' then (1 : ℝ) else 0) := by
  -- the integrand is the indicator of `(a - V', V)`, so the integral is the length of
  -- `(a - V', V) ∩ (0, a]`, that is `(min V a - (a - V')₊)₊` (paper:632-633)
  have hf : (fun s : ℝ => (if s < V then (1 : ℝ) else 0) * (if a - s < V' then (1 : ℝ) else 0)) =
      (Ioo (a - V') V).indicator 1 := by
    funext s
    have hs : a - s < V' ↔ a - V' < s := by constructor <;> intro h <;> linarith
    simp only [indicator_apply, mem_Ioo, Pi.one_apply, hs]
    by_cases h1 : s < V <;> by_cases h2 : a - V' < s <;> simp [h1, h2]
  have hI : (∫ s in (0 : ℝ)..a,
      (if s < V then (1 : ℝ) else 0) * (if a - s < V' then (1 : ℝ) else 0)) =
      volume.real (Ioo (a - V') V ∩ Ioc 0 a) := by
    rw [intervalIntegral.integral_of_le ha.le, hf, integral_indicator_one measurableSet_Ioo,
      measureReal_restrict_apply measurableSet_Ioo]
  rw [hI]
  rcases le_or_gt V a with hVa | hVa
  · rw [Ioo_inter_Ioc_of_left_le hVa, Real.volume_real_Ioo]
    rcases le_total V' a with h' | h'
    · rw [max_eq_right (by linarith : V - a ≤ 0), max_eq_right (by linarith : V' - a ≤ 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ a - V')]
      ring_nf
    · rw [max_eq_right (by linarith : V - a ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ V' - a),
        max_eq_right (by linarith : a - V' ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ V + V' - a),
        max_eq_left (by linarith : (0 : ℝ) ≤ V - 0)]
      ring
  · rw [Ioo_inter_Ioc_of_right_lt hVa, Real.volume_real_Ioc,
      max_eq_left (by linarith : (0 : ℝ) ≤ V + V' - a), max_eq_left (by linarith : (0 : ℝ) ≤ V - a)]
    rcases le_total V' a with h' | h'
    · rw [max_eq_right (by linarith : V' - a ≤ 0), max_eq_left (by linarith : (0 : ℝ) ≤ a - V'),
        max_eq_left (by linarith : (0 : ℝ) ≤ a - (a - V'))]
      ring
    · rw [max_eq_left (by linarith : (0 : ℝ) ≤ V' - a), max_eq_right (by linarith : a - V' ≤ 0),
        max_eq_left (by linarith : (0 : ℝ) ≤ a - 0)]
      ring

/-! ### Signs and symmetry of the sample sums -/

/-- `d₃` of the sample is nonnegative. -/
theorem third_Dn_nonneg (x : Fin n → Tor) (i : Fin n) : 0 ≤ third (Dn x) i :=
  third_nonneg (Dn_nonneg x) i

/-- The excess `wPair` is symmetric for a symmetric distance matrix. -/
theorem wPair_symm (κ c : ℝ) {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u) (u v : Fin n) :
    wPair κ c d u v = wPair κ c d v u :=
  excess_symm d hd (pot κ c d) u v

/-- The excess of the sample is symmetric. -/
theorem wPair_Dn_symm (κ c : ℝ) (x : Fin n → Tor) (u v : Fin n) :
    wPair κ c (Dn x) u v = wPair κ c (Dn x) v u :=
  wPair_symm κ c (Dn_symm x) u v

/-- The sum of the triple terms over the closed triples is nonnegative. -/
theorem closedSum_nonneg (κ c : ℝ) (d : Fin n → Fin n → ℝ) : 0 ≤ closedSum κ c d :=
  Finset.sum_nonneg fun S _ => minExcess_nonneg d (pot κ c d) S

/-- The sum of the triple terms over `𝓕⁺` is nonnegative. -/
theorem famSum_nonneg (κ c : ℝ) (d : Fin n → Fin n → ℝ) : 0 ≤ famSum κ c d :=
  Finset.sum_nonneg fun S _ => minExcess_nonneg d (pot κ c d) S

/-- The excess summed over the pairs is nonnegative. -/
theorem pairSum_wPair_nonneg (κ c : ℝ) (d : Fin n → Fin n → ℝ) : 0 ≤ pairSum (wPair κ c d) :=
  Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => excess_nonneg d (pot κ c d) u v

/-! ### Translation (`htrans` of `le_liminf_tuples`) -/

/-- `Dn` is invariant under a common translation of the points (`torDist_add_right`), and so is
every quantity computed from it. -/
theorem Dn_add_const (x : Fin n → Tor) (a : Tor) : Dn (fun i => x i + a) = Dn x := by
  funext i j
  simp only [Dn_apply, torDist_add_right]

/-- `d₃` of the sample is invariant under a common translation. -/
theorem third_Dn_add_const (x : Fin n → Tor) (a : Tor) (i : Fin n) :
    third (Dn fun j => x j + a) i = third (Dn x) i := by
  rw [Dn_add_const]

/-- The excess of the sample is invariant under a common translation. -/
theorem wPair_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) (i j : Fin n) :
    wPair κ c (Dn fun k => x k + a) i j = wPair κ c (Dn x) i j := by
  rw [Dn_add_const]

/-- The sum over the closed triples is invariant under a common translation. -/
theorem closedSum_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) :
    closedSum κ c (Dn fun i => x i + a) = closedSum κ c (Dn x) := by
  rw [Dn_add_const]

/-- The sum over `𝓕⁺` is invariant under a common translation. -/
theorem famSum_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) :
    famSum κ c (Dn fun i => x i + a) = famSum κ c (Dn x) := by
  rw [Dn_add_const]

/-- The pair term is invariant under a common translation. -/
theorem pairSum_wPair_Dn_add_const (κ c : ℝ) (x : Fin n → Tor) (a : Tor) :
    pairSum (wPair κ c (Dn fun i => x i + a)) = pairSum (wPair κ c (Dn x)) := by
  rw [Dn_add_const]

/-! ### Relabelling (`hperm` of `le_liminf_tuples`) -/

/-- Relabelling the points relabels the rows and columns of `Dn`. -/
theorem Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) :
    Dn (x ∘ σ) = fun i j => Dn x (σ i) (σ j) := rfl

/-- `d₃` of the relabelled sample. -/
theorem third_Dn_comp_perm (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    third (Dn (x ∘ σ)) i = third (Dn x) (σ i) :=
  third_comp_perm (Dn x) σ i

/-- The potentials of the relabelled sample. -/
theorem pot_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    pot κ c (Dn (x ∘ σ)) i = pot κ c (Dn x) (σ i) :=
  pot_comp_perm κ c (Dn x) σ i

/-- The excess of the relabelled sample. -/
theorem wPair_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (i j : Fin n) :
    wPair κ c (Dn (x ∘ σ)) i j = wPair κ c (Dn x) (σ i) (σ j) :=
  wPair_comp_perm κ c (Dn x) σ i j

/-- The triple term of a set in the relabelled sample is the triple term of the image set. -/
theorem minExcess_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    minExcess (Dn (x ∘ σ)) (pot κ c (Dn (x ∘ σ))) S =
      minExcess (Dn x) (pot κ c (Dn x)) (S.map σ.toEmbedding) :=
  minExcess_pot_comp_perm κ c (Dn x) σ S

/-- The pair term is invariant under relabelling. -/
theorem pairSum_wPair_Dn_comp_perm (κ c : ℝ) (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) :
    pairSum (wPair κ c (Dn (x ∘ σ))) = pairSum (wPair κ c (Dn x)) := by
  have h : wPair κ c (Dn (x ∘ σ)) = fun a b => wPair κ c (Dn x) (σ a) (σ b) :=
    funext fun a => funext fun b => wPair_Dn_comp_perm κ c x σ a b
  rw [h, pairSum_comp_perm _ (wPair_symm κ c (Dn_symm x))]

/-- The sum over the closed triples of the relabelled sample, for a sample without ties. -/
theorem closedSum_Dn_comp_perm (κ c : ℝ) {x : Fin n → Tor}
    (hx : ∀ i a b, a ≠ i → b ≠ i → a ≠ b → Dn x i a ≠ Dn x i b) (σ : Equiv.Perm (Fin n)) :
    closedSum κ c (Dn (x ∘ σ)) = closedSum κ c (Dn x) :=
  closedSum_comp_perm κ c hx σ

/-- The sum over `𝓕⁺` of the relabelled sample, for a sample without ties. -/
theorem famSum_Dn_comp_perm (κ c : ℝ) {x : Fin n → Tor}
    (hx : ∀ i a b, a ≠ i → b ≠ i → a ≠ b → Dn x i a ≠ Dn x i b) (σ : Equiv.Perm (Fin n)) :
    famSum κ c (Dn (x ∘ σ)) = famSum κ c (Dn x) :=
  famSum_comp_perm κ c hx σ

/-! ### Measurability of the sample forms (`hmeas` of `le_liminf_tuples`) -/

/-- An entry of `Dn` is a measurable function of the sample. -/
theorem measurable_Dn_apply (i j : Fin n) : Measurable fun x : Fin n → Tor => Dn x i j :=
  (measurable_torDist_apply i j).const_mul _

/-- `Dn` is a measurable map from the samples to the distance matrices; composed with the
measurability results above it gives every `hmeas` of the term packages. -/
theorem measurable_Dn : Measurable fun x : Fin n → Tor => Dn x :=
  measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => measurable_Dn_apply i j

/-- `d₃` of a point is a measurable function of the sample. -/
theorem measurable_third_Dn (i : Fin n) : Measurable fun x : Fin n → Tor => third (Dn x) i :=
  (measurable_third i).comp measurable_Dn

/-- The potential of a point is a measurable function of the sample. -/
theorem measurable_pot_Dn (κ c : ℝ) (i : Fin n) :
    Measurable fun x : Fin n → Tor => pot κ c (Dn x) i :=
  (measurable_pot κ c i).comp measurable_Dn

/-- The excess of a pair is a measurable function of the sample. -/
theorem measurable_wPair_Dn (κ c : ℝ) (i j : Fin n) :
    Measurable fun x : Fin n → Tor => wPair κ c (Dn x) i j :=
  (measurable_wPair κ c i j).comp measurable_Dn

/-- The triple term of a fixed set is a measurable function of the sample. -/
theorem measurable_minExcess_Dn (κ c : ℝ) (S : Finset (Fin n)) :
    Measurable fun x : Fin n → Tor => minExcess (Dn x) (pot κ c (Dn x)) S :=
  (measurable_minExcess_pot κ c S).comp measurable_Dn

/-- The sum over the closed triples is a measurable function of the sample. -/
theorem measurable_closedSum_Dn (κ c : ℝ) :
    Measurable fun x : Fin n → Tor => closedSum κ c (Dn x) :=
  (measurable_closedSum κ c).comp measurable_Dn

/-- The sum over `𝓕⁺` is a measurable function of the sample. -/
theorem measurable_famSum_Dn (κ c : ℝ) :
    Measurable fun x : Fin n → Tor => famSum κ c (Dn x) :=
  (measurable_famSum κ c).comp measurable_Dn

/-- The pair term is a measurable function of the sample. -/
theorem measurable_pairSum_wPair_Dn (κ c : ℝ) :
    Measurable fun x : Fin n → Tor => pairSum (wPair κ c (Dn x)) :=
  (measurable_pairSum_wPair κ c).comp measurable_Dn

/-- The event `C` of a fixed set is a measurable set of samples. -/
theorem measurableSet_strict_Dn (S : Finset (Fin n)) :
    MeasurableSet {x : Fin n → Tor |
      ∀ v ∈ S, ∀ u ∈ S, u ≠ v → ∀ q, q ∉ S → Dn x v u < Dn x v q} :=
  measurable_Dn (measurableSet_strict S)

/-- `measurableSet_strict_Dn` with the named event `strictC`: the event `C` of a fixed set is
a measurable set of samples. -/
theorem measurableSet_strictC_Dn (S : Finset (Fin n)) :
    MeasurableSet {x : Fin n → Tor | strictC (Dn x) S} :=
  measurable_Dn (measurableSet_strictC S)

end

end TSPConstant
