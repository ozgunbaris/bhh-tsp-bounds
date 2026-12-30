/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Group.Basic
import TSPConstantL2.Claim.Rank
import TSPConstantL2.Limit.Sample
import TSPConstantL2.Limit.GroupC
import TSPConstantL2.Prob.SampleExt

/-!
# The group term of the claims: restriction, pathwise bound, measurability, integrability

Labels W2 and W3 of `PLAN.md` Section 3.5, in the form of the phase-1 lemmas of the group term
(`TSPConstant/Prob/SampleExt/Group.lean`, `TSPConstant/Limit/GroupFacts.lean`) with the claim
`C` in place of the degree term `M`:

* `claimTerm_transport_emb`: the claim transported by an embedding `Fin m ↪ Fin n` that respects
  `N₂`, `N₃` on a set holding the point and its three nearest points;
* `groupTermC_eq_of_strictC` (**Lemma 5.13**): on the event `Ecg` of four points and without ties
  among the distances from each of them, the group term `Δ'(G) - C(G)` computed in the whole
  sample equals that of the `4 × 4` matrix of their distances;
* `sum_groupEventC_le_groupSumC`: at most four orderings of a closed group have the strictly
  longest pair first, so the group terms of such orderings sum to at most `4 groupSumC`;
* `measurable_groupTermC`, `measurable_chi4C`, `chi4C_rot`, `chi4C_le` (`χ₄^C ≤ 6κR` for
  distances at most `R`, since `χ₄^C ≤ Δ`), and the integrability of the integrand of `WC_def`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace GroupCS4

variable {n : ℕ}

/-! ### Transport of the claim by an embedding -/

/-- **Transport of the claim** along an embedding `f : Fin m ↪ Fin n` that respects the two and
three nearest points of the points of a set `Q` containing `u` and its three nearest points. -/
theorem claimTerm_transport_emb {m : ℕ} {N : NearData n} {N' : NearData m} (f : Fin m ↪ Fin n)
    {w : Fin n → Fin n → ℝ} {w' : Fin m → Fin m → ℝ} (hw : ∀ a b, w' a b = w (f a) (f b))
    {Q : Finset (Fin m)} {u : Fin m} (hu : u ∈ Q) (hQ3 : N'.n3 u ⊆ Q)
    (hQ3' : N.n3 (f u) ⊆ Q.map f)
    (h2 : ∀ a ∈ Q, ∀ q ∈ Q, q ∈ N'.n2 a ↔ f q ∈ N.n2 (f a))
    (h3 : ∀ a ∈ Q, ∀ q ∈ Q, q ∈ N'.n3 a ↔ f q ∈ N.n3 (f a))
    (hc2 : ∀ a ∈ Q, (N'.n2 a).card = 2) (hc2' : ∀ a ∈ Q, (N.n2 (f a)).card = 2) :
    N'.claimTerm w' u = N.claimTerm w (f u) := by
  classical
  have hn3 : N.n3 (f u) = (N'.n3 u).map f := by
    ext y
    constructor
    · intro hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp (hQ3' hy)
      exact Finset.mem_map_of_mem _ ((h3 u hu q hq).mpr hy)
    · intro hy
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
      exact (h3 u hu q (hQ3 hq)).mp hq
  have hclosed : ∀ S ⊆ Q, S.card = 3 → ∀ a ∈ S,
      (N'.IsClosedIn a S ↔ N.IsClosedIn (f a) (S.map f)) := by
    intro S hSQ hS a ha
    have haQ := hSQ ha
    rw [ClaimS4.isClosedIn_iff N' ha hS (hc2 a haQ),
      ClaimS4.isClosedIn_iff N (a := f a) (Finset.mem_map_of_mem f ha)
        (by rw [Finset.card_map, hS]) (hc2' a haQ)]
    constructor
    · intro h y hy hya
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hy
      have hqa : q ≠ a := fun h' => hya (by rw [h'])
      exact (h2 a haQ q (hSQ hq)).mp (h q hq hqa)
    · intro h q hq hqa
      have := h (f q) (Finset.mem_map_of_mem _ hq) (fun h' => hqa (f.injective h'))
      exact (h2 a haQ q (hSQ hq)).mpr this
  have hfam : ∀ S ⊆ Q, (S ∈ N'.famPlus ↔ S.map f ∈ N.famPlus) := by
    intro S hSQ
    rw [NearData.mem_famPlus, NearData.mem_famPlus, Finset.card_map]
    refine and_congr_right fun hS => ⟨?_, ?_⟩
    · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
      exact ⟨f a, Finset.mem_map_of_mem _ ha, f b, Finset.mem_map_of_mem _ hb,
        fun h' => hab (f.injective h'), (hclosed S hSQ hS a ha).mp hca,
        (hclosed S hSQ hS b hb).mp hcb⟩
    · rintro ⟨a, ha, b, hb, hab, hca, hcb⟩
      obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨b', hb', rfl⟩ := Finset.mem_map.mp hb
      exact ⟨a', ha', b', hb', fun h' => hab (by rw [h']), (hclosed S hSQ hS a' ha').mpr hca,
        (hclosed S hSQ hS b' hb').mpr hcb⟩
  unfold NearData.claimTerm
  rw [hn3, WP_P2a.minOn_map]
  refine (ClaimS4.minOn_congr fun p hp => ?_).symm
  have hpQ := hQ3 hp
  simp only [Function.comp_apply]
  have hsh : N.share (f u) (f p) = N'.share u p := by
    have e1 := h3 p hpQ u hu
    have e2 := h2 u hu p hpQ
    have e3 := h2 p hpQ u hu
    unfold NearData.share
    by_cases c1 : u ∈ N'.n3 p
    · have c1' : f u ∈ N.n3 (f p) := e1.mp c1
      by_cases c2 : p ∈ N'.n2 u <;> by_cases c3 : u ∈ N'.n2 p <;>
        simp [c1, c1', c2, c3, e2.mp, e3.mp, mt e2.mpr, mt e3.mpr]
    · have c1' : f u ∉ N.n3 (f p) := mt e1.mpr c1
      simp [c1, c1']
  have hpart : N.partners (f u) (f p) = (N'.partners u p).map f := by
    unfold NearData.partners
    rw [hn3, Finset.filter_map]
    congr 1
    refine Finset.filter_congr fun p' hp' => ?_
    have hp'Q := hQ3 hp'
    have hS : ({u, p, p'} : Finset (Fin m)) ⊆ Q := by
      intro y hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact hu
      · exact hpQ
      · exact hp'Q
    have hmap : ({f u, f p, f p'} : Finset (Fin n)) = ({u, p, p'} : Finset (Fin m)).map f := by
      simp [Finset.map_insert, Finset.map_singleton]
    simp only [Function.comp_apply, ne_eq, EmbeddingLike.apply_eq_iff_eq]
    rw [hmap, ← hfam _ hS, ← h2 u hu p hpQ, ← h2 u hu p' hp'Q]
  have htau : N.tauC w (f u) (f p) = N'.tauC w' u p := by
    unfold NearData.tauC
    rw [hpart, ClaimS4.maxOn_map]
    refine ClaimS4.maxOn_congr fun p' _ => ?_
    simp only [Function.comp_apply, hw]
  rw [hsh, htau, hw]

/-! ### The restriction lemma (Lemma 5.13) -/

theorem groupTermC_eq_groupTerm (κ c : ℝ) (d : Fin n → Fin n → ℝ) (G : Finset (Fin n)) :
    groupTermC κ c d G = groupTerm κ c d G + ∑ x ∈ G, (sampleNear d).degTerm (wPair κ c d) x -
      ∑ x ∈ G, (sampleNear d).claimTerm (wPair κ c d) x := by
  unfold groupTermC groupTerm
  ring

/-- **The group term of the claims transported by an embedding** of all the points `Fin m`. -/
theorem groupTermC_map {m : ℕ} (hm : 3 ≤ m) {d : Fin n → Fin n → ℝ} {d' : Fin m → Fin m → ℝ}
    (f : Fin m ↪ Fin n) (κ c : ℝ) (hd : ∀ a b, d' a b = d (f a) (f b))
    (h3 : ∀ a, third d' a = third d (f a))
    (h2G : ∀ i, (nearest d' 2 i).map f = nearest d 2 (f i))
    (h3G : ∀ i, (nearest d' 3 i).map f = nearest d 3 (f i)) :
    groupTermC κ c d (Finset.univ.map f) = groupTermC κ c d' Finset.univ := by
  have hw := wPair_map f κ c hd h3
  rw [groupTermC_eq_groupTerm, groupTermC_eq_groupTerm,
    groupTerm_map f κ c hd h3 (fun i _ => h2G i) (fun i _ => h3G i)]
  have hdeg : ∑ x ∈ Finset.univ.map f, (sampleNear d).degTerm (wPair κ c d) x =
      ∑ i, (sampleNear d').degTerm (wPair κ c d') i := by
    rw [Finset.sum_map]
    exact Finset.sum_congr rfl fun i _ => degTerm_map f κ c hd h3 (h3G i)
  have hcl : ∑ x ∈ Finset.univ.map f, (sampleNear d).claimTerm (wPair κ c d) x =
      ∑ i, (sampleNear d').claimTerm (wPair κ c d') i := by
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun i _ => (claimTerm_transport_emb f (fun a b => hw a b)
      (Finset.mem_univ i) (Finset.subset_univ _) ?_ ?_ ?_ ?_ ?_).symm
    · intro y hy
      change y ∈ nearest d 3 (f i) at hy
      rw [← h3G i] at hy
      obtain ⟨q, -, rfl⟩ := Finset.mem_map.mp hy
      exact Finset.mem_map_of_mem f (Finset.mem_univ q)
    · intro a _ q _
      change q ∈ nearest d' 2 a ↔ f q ∈ nearest d 2 (f a)
      rw [← h2G a, Finset.mem_map']
    · intro a _ q _
      change q ∈ nearest d' 3 a ↔ f q ∈ nearest d 3 (f a)
      rw [← h3G a, Finset.mem_map']
    · intro a _
      change (nearest d' 2 a).card = 2
      exact card_nearest d' (by omega) a
    · intro a _
      change (nearest d 2 (f a)).card = 2
      rw [← h2G a, Finset.card_map]
      exact card_nearest d' (by omega) a
  rw [hdeg, hcl]

/-- **Lemma 5.13**: on the event `Ecg` of the points `t` (`strictC`), without ties among the
distances from each of them to the others, the group term of the claims of these points computed
in the whole matrix equals that of the `m × m` matrix of their distances. -/
theorem groupTermC_eq_of_strictC (κ c : ℝ) {m : ℕ} (hm : 4 ≤ m) {d : Fin n → Fin n → ℝ}
    (t : Fin m ↪ Fin n) (hstrict : strictC d (Finset.univ.map t))
    (hties : ∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (t i) (t j) ≠ d (t i) (t k)) :
    groupTermC κ c d (Finset.univ.map t) =
      groupTermC κ c (fun i j => d (t i) (t j)) Finset.univ :=
  groupTermC_map (by omega) t κ c (fun _ _ => rfl) (third_map_of_strictC hm t hstrict hties)
    (fun i => nearest_map_of_strictC t hstrict hties i (by omega))
    (fun i => nearest_map_of_strictC t hstrict hties i (by omega))

/-- The group term of the claims of a closed group is nonnegative (Lemma 5.3(c)). -/
theorem groupTermC_nonneg_of_mem (κ c : ℝ) {d : Fin n → Fin n → ℝ} (hd : ∀ u v, d u v = d v u)
    {G : Finset (Fin n)} (hG : G ∈ (sampleNear d).groups) : 0 ≤ groupTermC κ c d G :=
  NearData.groupTermC_nonneg hG (excess_nonneg d (pot κ c d)) (excess_symm d hd (pot κ c d))

/-- **Pathwise bound of the group terms of the claims by the event `Ecg`**: the phase-1
`sum_groupEvent_le_groupSum` with `groupTermC` and `groupSumC`. -/
theorem sum_groupEventC_le_groupSumC (κ c : ℝ) {d : Fin n → Fin n → ℝ}
    (hd : ∀ u v, d u v = d v u) (P : (Fin (3 + 1) ↪ Fin n) → Prop) [DecidablePred P]
    (hP : ∀ t, P t → strictC d (Finset.univ.map t) ∧
      (∀ i j k, j ≠ i → k ≠ i → j ≠ k → d (t i) (t j) ≠ d (t i) (t k)) ∧
      ∀ i j : Fin (3 + 1), i < j → (i, j) ≠ (0, 1) → d (t i) (t j) < d (t 0) (t 1)) :
    ∑ t : Fin (3 + 1) ↪ Fin n, (if P t then
        groupTermC κ c (fun i j => d (t i) (t j)) Finset.univ else 0) ≤
      4 * groupSumC κ c d := by
  classical
  unfold groupSumC
  exact WP_P2b.sum_ite_le_mul_sum P (fun t => Finset.univ.map t) (sampleNear d).groups
    (fun t => groupTermC κ c (fun i j => d (t i) (t j)) Finset.univ)
    (fun G => groupTermC κ c d G)
    (fun G hG => groupTermC_nonneg_of_mem κ c hd hG)
    (fun t ht => ⟨mem_groups_of_strictC (by rw [Finset.card_map, Finset.card_univ,
      Fintype.card_fin]) (hP t ht).1,
      (groupTermC_eq_of_strictC κ c (by norm_num) t (hP t ht).1 (hP t ht).2.1).symm⟩)
    4 fun G _ => WP_P2b.card_longest_le_four hd P (fun t ht => (hP t ht).2.2) G

/-! ### Measurability -/

/-- The group term of the claims of a fixed set is a measurable function of the matrix. -/
theorem measurable_groupTermC (κ c : ℝ) (G : Finset (Fin n)) :
    Measurable fun d : Fin n → Fin n → ℝ => groupTermC κ c d G :=
  ((measurable_pathMin_wPair κ c G).sub (measurable_sum_famPlus_subset κ c G)).sub
    (Finset.measurable_sum _ fun x _ => ClaimS4.measurable_claimTerm κ c x)

theorem measurable_groupTermC_restrict_Dn (κ c : ℝ) {m : ℕ} (t : Fin m ↪ Fin n) :
    Measurable fun x : Fin n → Tor => groupTermC κ c (fun i j => Dn x (t i) (t j)) Finset.univ :=
  (measurable_groupTermC κ c Finset.univ).comp (measurable_Dn_restrict t)

/-! ### The group term of four plane points -/

theorem chi4C_eq_groupTermC (κ c : ℝ) (x : Fin 4 → Pt) :
    chi4C κ c x = groupTermC κ c (fun i j => euclidDist (x i) (x j)) Finset.univ := rfl

theorem chi4C_congr {κ c : ℝ} {x y : Fin 4 → Pt}
    (h : ∀ i j, euclidDist (x i) (x j) = euclidDist (y i) (y j)) :
    chi4C κ c x = chi4C κ c y := by
  have hd : (fun i j => euclidDist (x i) (x j)) = fun i j => euclidDist (y i) (y j) :=
    funext fun i => funext fun j => h i j
  rw [chi4C_eq_groupTermC, chi4C_eq_groupTermC, hd]

theorem chi4C_rot (κ c θ : ℝ) (x : Fin 4 → Pt) :
    chi4C κ c (fun i => rot θ (x i)) = chi4C κ c x :=
  chi4C_congr fun i j => euclidDist_rot θ (x i) (x j)

theorem measurable_chi4C (κ c : ℝ) : Measurable (chi4C κ c) := by
  have hd : Measurable fun x : Fin 4 → Pt => fun i j : Fin 4 => euclidDist (x i) (x j) := by
    refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun j => ?_
    have hc : Continuous fun x : Fin 4 → Pt => euclidDist (x i) (x j) := by
      unfold BHHBounds.euclidDist BHHBounds.sqDist
      fun_prop
    exact hc.measurable
  exact (measurable_groupTermC κ c (Finset.univ : Finset (Fin 4))).comp hd

/-- `χ₄^C ≤ 6κR` when the six distances are at most `R`: the triple terms and the claims are
nonnegative, so `χ₄^C ≤ Δ`, the weight of a path through the four points, three excesses of at
most `2κR` each. -/
theorem chi4C_le {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0) {x : Fin 4 → Pt} {R : ℝ}
    (hR : ∀ i j, euclidDist (x i) (x j) ≤ R) : chi4C κ c x ≤ 6 * κ * R := by
  have hR0 : 0 ≤ R := (BHHBounds.euclidDist_self (x 0)).symm.le.trans (hR 0 0)
  set d : Fin 4 → Fin 4 → ℝ := fun i j => euclidDist (x i) (x j) with hd
  have hw : ∀ u v, wPair κ c d u v ≤ 2 * κ * R := fun u v =>
    WP_T8.wPair_le hκ hc hR0 hR (fun i j => BHHBounds.euclidDist_nonneg _ _) u v
  have hpath : pathMin (wPair κ c d) Finset.univ ≤
      wPair κ c d 0 1 + wPair κ c d 1 2 + wPair κ c d 2 3 :=
    pathMin_le (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _) (Finset.mem_univ _)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hF : 0 ≤ ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ),
      minExcess d (pot κ c d) S := Finset.sum_nonneg fun S _ => minExcess_nonneg _ _ _
  have hC : 0 ≤ ∑ i, (sampleNear d).claimTerm (wPair κ c d) i :=
    Finset.sum_nonneg fun i _ => NearData.claimTerm_nonneg (excess_nonneg _ _) i
  have he : chi4C κ c x = pathMin (wPair κ c d) Finset.univ -
      ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ), minExcess d (pot κ c d) S -
      ∑ i, (sampleNear d).claimTerm (wPair κ c d) i := rfl
  rw [he]
  linarith [hw 0 1, hw 1 2, hw 2 3]

theorem chi4C_config4_le {κ c : ℝ} (hκ : 0 ≤ κ) (hc : c ≤ 0) {r : ℝ} (hr : 0 ≤ r)
    {p : Pt × Pt} (hp : p ∈ shapeD4) :
    chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] ≤ 6 * κ * r :=
  chi4C_le hκ hc (WP_T8.dist_config4_le hr hp)

/-! ### Integrability of the integrand of `WC_def` -/

theorem measurable_WC_integrand (κ c : ℝ) :
    Measurable fun q : (Pt × Pt) × ℝ => q.2 ^ 5 *
      chi4C κ c ![(0, 0), (q.2, 0), q.2 • q.1.1, q.2 • q.1.2] *
        Real.exp (-(q.2 ^ 2 * U4 ![(0, 0), (1, 0), q.1.1, q.1.2])) := by
  have h1 : Measurable fun q : (Pt × Pt) × ℝ =>
      chi4C κ c ![(0, 0), (q.2, 0), q.2 • q.1.1, q.2 • q.1.2] :=
    (measurable_chi4C κ c).comp (measurable_config4.comp measurable_swap)
  have h2 : Measurable fun q : (Pt × Pt) × ℝ => U4 ![(0, 0), (1, 0), q.1.1, q.1.2] :=
    measurable_U4.comp (WP_T8.measurable_shape4.comp measurable_fst)
  exact ((measurable_snd.pow_const 5).mul h1).mul
    (Real.measurable_exp.comp ((measurable_snd.pow_const 2).mul h2).neg)

theorem norm_WC_integrand_le {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {p : Pt × Pt}
    (hp : p ∈ shapeD4) {U : ℝ} (hU : U ≤ U4 ![(0, 0), (1, 0), p.1, p.2]) {r : ℝ} (hr : 0 < r) :
    ‖r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))‖ ≤
      6 * κ * (r ^ 6 * Real.exp (-(r ^ 2 * U))) := by
  have h0 := chi4C_nonneg κ c ![(0, 0), (r, 0), r • p.1, r • p.2]
  have h1 := chi4C_config4_le hκ.le hc.le hr.le hp
  have he : Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) ≤ Real.exp (-(r ^ 2 * U)) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg r])
  have hpos : 0 ≤ r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
      Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg hpos]
  have hr5 : 0 ≤ r ^ 5 := by positivity
  have hE : 0 ≤ Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := by positivity
  calc r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))
      ≤ r ^ 5 * (6 * κ * r) * Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) := by
        gcongr
    _ ≤ r ^ 5 * (6 * κ * r) * Real.exp (-(r ^ 2 * U)) := by
        have : 0 ≤ r ^ 5 * (6 * κ * r) := by positivity
        gcongr
    _ = 6 * κ * (r ^ 6 * Real.exp (-(r ^ 2 * U))) := by ring

/-- For every shape of `𝒟₄` the size integrand of `WC_def` is integrable on `(0, ∞)`. -/
theorem integrableOn_WC_size {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) {p : Pt × Pt}
    (hp : p ∈ shapeD4) :
    IntegrableOn (fun r : ℝ => r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
      Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))) (Ioi 0) := by
  have hU : 0 < U4 ![(0, 0), (1, 0), p.1, p.2] := lt_of_lt_of_le Real.pi_pos (pi_le_U4 p)
  have hg := ((integrable_pow_mul_exp_neg_sq 6 hU).const_mul (6 * κ)).integrableOn
    (s := Ioi (0 : ℝ))
  refine hg.mono' ?_ ?_
  · exact ((measurable_WC_integrand κ c).comp
      (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    exact norm_WC_integrand_le hκ hc hp le_rfl hr

/-- **The shape integrand of `WC_def` is integrable on `𝒟₄`** (the integrability that gives a
lower bound of `WC_def` its intended meaning). -/
theorem integrableOn_WC_shape {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) :
    IntegrableOn (fun p : Pt × Pt => ∫ r in Ioi (0 : ℝ),
      r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))) shapeD4 := by
  have hfin : volume shapeD4 ≠ ∞ := by
    have hsub : shapeD4 ⊆ cdisk ((0, 0) : Pt) 1 ×ˢ cdisk ((0, 0) : Pt) 1 :=
      fun p hp => ⟨hp.1, hp.2.2.1⟩
    refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
    rw [Measure.volume_eq_prod Pt Pt, Measure.prod_prod]
    exact ENNReal.mul_ne_top (volume_cdisk_ne_top _ _) (volume_cdisk_ne_top _ _)
  have hmeas : StronglyMeasurable fun p : Pt × Pt => ∫ r in Ioi (0 : ℝ),
      r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
        Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2])) :=
    (measurable_WC_integrand κ c).stronglyMeasurable.integral_prod_right'
  refine Measure.integrableOn_of_bounded hfin hmeas.aestronglyMeasurable
    (M := ∫ r in Ioi (0 : ℝ), 6 * κ * (r ^ 6 * Real.exp (-(r ^ 2 * Real.pi)))) ?_
  filter_upwards [ae_restrict_mem measurableSet_shapeD4] with p hp
  refine norm_integral_le_of_norm_le
    ((integrable_pow_mul_exp_neg_sq 6 Real.pi_pos).const_mul (6 * κ)).integrableOn ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact norm_WC_integrand_le hκ hc hp (pi_le_U4 p) hr

end GroupCS4

end

end TSPConstantL2
