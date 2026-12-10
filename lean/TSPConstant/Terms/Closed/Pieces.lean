/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Closed.Planar

/-!
# The disjoint pieces of Lemma 6.1 at the marked triple

Helper module of `Terms/Closed` (package WP-T3). For a triangle of size `r`, angle `θ` and shape
`z ∈ shapeS` (the marked points `V r θ z`), admissible data `D` for the shape `(z.1, |z.2|)` and
the level `ζ` (Definition 6.4, `def:data`) give the box `A` and the strips `F_{i,n}` of Lemma 6.1
(`lem:pieces`, paper:732-777), scaled by `r` (paper:886-889):

* each piece is a void event of the torus image of a union of three disks, or the difference of
  two such events, and lies in the joint event of the closed term at the level
  `x = 2κrζ + c` (`eventually_voidT_subset`);
* the pieces are pairwise disjoint (the disjointness step of Lemma 6.1, paper:766-771);
* their probabilities tend to `e^{-U}` and `e^{-U}(1 - e^{-Δ})` (paper:749, paper:773-776), whose
  sum is at least the Poisson value `hval D r` of (6.3) for the bounds `Ū⁺`, `Ū_{i,n}` and `Δ_{i,n}`
  of the data (paper:890-895).

The result is `ofReal_hval_le_closedLam`: `hval D r` is at most the lower limit `closedLam` of the
conditional probabilities at the level `2κrζ + c`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T3

/-! ### Disjoint measurable pieces -/

/-- A list of pairwise disjoint measurable subsets of `E` has total measure at most `μ E`. -/
theorem list_sum_measure_le {α : Type*} [MeasurableSpace α] (μ : Measure α) :
    ∀ (L : List (Set α)) (E : Set α), (∀ s ∈ L, MeasurableSet s) → L.Pairwise Disjoint →
      (∀ s ∈ L, s ⊆ E) → (L.map μ).sum ≤ μ E
  | [], _, _, _, _ => by simp
  | s :: L, E, hm, hp, hsub => by
    rw [List.pairwise_cons] at hp
    have hs := hm s List.mem_cons_self
    have h1 : (L.map μ).sum ≤ μ (E \ s) :=
      list_sum_measure_le μ L (E \ s) (fun t ht => hm t (List.mem_cons_of_mem _ ht)) hp.2
        fun t ht x hx => ⟨hsub t (List.mem_cons_of_mem _ ht) hx,
          fun hxs => Set.disjoint_left.mp (hp.1 t ht) hxs hx⟩
    rw [List.map_cons, List.sum_cons]
    calc μ s + (L.map μ).sum ≤ μ s + μ (E \ s) := by gcongr
      _ = μ (s ∪ E) := measure_add_sdiff hs.nullMeasurableSet E
      _ = μ E := by rw [union_eq_right.mpr (hsub s List.mem_cons_self)]

/-- **Measure of the pieces**: a set `A` and lists of sets `F i s` (one list per vertex), pairwise
disjoint and contained in `E`, have total measure at most `μ E`. -/
theorem measure_pieces_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {E A : Set α}
    {L : Fin 3 → List TStrip} {F : Fin 3 → TStrip → Set α}
    (hF : ∀ i, ∀ s ∈ L i, MeasurableSet (F i s))
    (hAE : A ⊆ E) (hFE : ∀ i, ∀ s ∈ L i, F i s ⊆ E)
    (hAF : ∀ i, ∀ s ∈ L i, Disjoint A (F i s))
    (hFF : ∀ i j, i ≠ j → ∀ s ∈ L i, ∀ s' ∈ L j, Disjoint (F i s) (F j s'))
    (hFL : ∀ i, (L i).Pairwise fun s s' => Disjoint (F i s) (F i s')) :
    μ A + ∑ i, ((L i).map fun s => μ (F i s)).sum ≤ μ E := by
  set Q : Fin 3 → Set α := fun i => ⋃ s ∈ L i, F i s with hQ
  have hQm : ∀ i, MeasurableSet (Q i) := fun i =>
    MeasurableSet.biUnion (L i).finite_toSet.countable fun s hs => hF i s hs
  have hQ1 : ∀ i, ((L i).map fun s => μ (F i s)).sum ≤ μ (Q i) := by
    intro i
    have h := list_sum_measure_le μ ((L i).map (F i)) (Q i)
      (fun t ht => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact hF i s hs)
      (List.pairwise_map.mpr (hFL i))
      (fun t ht => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
        exact fun x hx => mem_iUnion₂.mpr ⟨s, hs, hx⟩)
    rwa [List.map_map] at h
  have hdisjQ : Pairwise (Function.onFun Disjoint Q) := by
    intro i j hij
    simp only [Function.onFun, hQ]
    rw [Set.disjoint_iUnion₂_left]
    intro s hs
    rw [Set.disjoint_iUnion₂_right]
    intro s' hs'
    exact hFF i j hij s hs s' hs'
  have hAQ : Disjoint A (⋃ i, Q i) := by
    rw [Set.disjoint_iUnion_right]
    intro i
    simp only [hQ]
    rw [Set.disjoint_iUnion₂_right]
    intro s hs
    exact hAF i s hs
  calc μ A + ∑ i, ((L i).map fun s => μ (F i s)).sum ≤ μ A + ∑ i, μ (Q i) := by
        gcongr with i
        exact hQ1 i
    _ = μ A + μ (⋃ i, Q i) := by rw [measure_iUnion hdisjQ hQm, tsum_fintype]
    _ = μ (A ∪ ⋃ i, Q i) := (measure_union hAQ (MeasurableSet.iUnion hQm)).symm
    _ ≤ μ E := measure_mono (union_subset hAE
        (iUnion_subset fun i => iUnion₂_subset fun s hs => hFE i s hs))

/-! ### Arithmetic of the vertices `i, i + 1, i + 2` of `Fin 3` -/

theorem fin3_ne_cases {a b : Fin 3} (h : a ≠ b) : b = a + 1 ∨ b = a + 2 := by
  revert a b
  decide

theorem fin3_pair {a b : Fin 3} (h : a ≠ b) :
    ∃ k : Fin 3, (a = k + 1 ∧ b = k + 2) ∨ (a = k + 2 ∧ b = k + 1) := by
  revert a b
  decide

theorem fin3_cases_at (i a : Fin 3) : a = i ∨ a = i + 1 ∨ a = i + 2 := by
  revert i a
  decide

theorem fin3_add_one_ne (i : Fin 3) : i + 1 ≠ i := by
  revert i
  decide

theorem fin3_add_two_ne (i : Fin 3) : i + 2 ≠ i := by
  revert i
  decide

theorem fin3_add_two_ne_one (i : Fin 3) : i + 2 ≠ i + 1 := by
  revert i
  decide

theorem fin3_one_one (i : Fin 3) : i + 1 + 1 = i + 2 := by
  revert i
  decide

theorem fin3_one_two (i : Fin 3) : i + 1 + 2 = i := by
  revert i
  decide

theorem fin3_two_one (i : Fin 3) : i + 2 + 1 = i := by
  revert i
  decide

theorem fin3_two_two (i : Fin 3) : i + 2 + 2 = i + 1 := by
  revert i
  decide

/-! ### The numbers of a strip and of the data -/

theorem radii_self (i : Fin 3) (s : TStrip) : s.radii i i = s.sLo := by
  simp [TStrip.radii]

theorem radii_one (i : Fin 3) (s : TStrip) : s.radii i (i + 1) = s.b1 := by
  simp [TStrip.radii]

theorem radii_two (i : Fin 3) (s : TStrip) : s.radii i (i + 2) = s.b2 := by
  simp [TStrip.radii]

/-- The radii of a strip with `s_{i,n-1}` (here `sHi`) at the vertex `i`. -/
def hiRadii (i : Fin 3) (s : TStrip) : Fin 3 → ℝ :=
  fun j => if j = i then s.sHi else if j = i + 1 then s.b1 else s.b2

theorem hiRadii_self (i : Fin 3) (s : TStrip) : hiRadii i s i = s.sHi := by
  simp [hiRadii]

theorem hiRadii_one (i : Fin 3) (s : TStrip) : hiRadii i s (i + 1) = s.b1 := by
  simp [hiRadii]

theorem hiRadii_two (i : Fin 3) (s : TStrip) : hiRadii i s (i + 2) = s.b2 := by
  simp [hiRadii]

theorem hiRadii_of_ne {i a : Fin 3} (h : a ≠ i) (s : TStrip) : hiRadii i s a = s.radii i a := by
  simp [hiRadii, TStrip.radii, h]

/-- `τ̄_j + τ̄_{j+1} = ā` of the pair `{j, j + 1}` (proof of Lemma 6.1, paper:756). -/
theorem tauBar_add (D : TData) (j : Fin 3) : D.tauBar j + D.tauBar (j + 1) = D.aPair (j + 2) := by
  unfold TData.tauBar
  rw [fin3_one_one, fin3_one_two]
  ring

theorem side_le_longSide (z : Pt) {a b : Fin 3} (h : a ≠ b) : side z a b ≤ longSide z a := by
  rcases fin3_ne_cases h with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

theorem side_symm (z : Pt) (a b : Fin 3) : side z a b = side z b a :=
  BHHBounds.euclidDist_symm _ _

/-- A strip of the vertex `i` has radii above `τ̄_j` at the other two vertices `j` (proof of
Lemma 6.1, paper:768). -/
theorem tauBar_le_radii {κ c ζ : ℝ} {z : Pt} {D : TData} (hD : D.Admissible κ c z ζ)
    {i : Fin 3} {s : TStrip} (hs : s ∈ D.strips i) {j : Fin 3} (hj : j ≠ i) :
    D.tauBar j ≤ s.radii i j := by
  obtain ⟨-, h2, h3, h4, h5, -⟩ := hD.strip_ok i s hs
  rcases fin3_cases_at i j with rfl | rfl | rfl
  · exact absurd rfl hj
  · rw [radii_one]
    have e := tauBar_add D i
    have := le_max_left (D.aPair (i + 2) - s.sLo) (D.mu (i + 1))
    linarith
  · rw [radii_two]
    have e := tauBar_add D (i + 2)
    rw [fin3_two_one, fin3_two_two] at e
    have := le_max_left (D.aPair (i + 1) - s.sLo) (D.mu (i + 2))
    linarith

/-- The box `A` of Lemma 6.1: `τ⁺_a ≥ μ_a ≥ m_a` and `τ⁺_{k+1} + τ⁺_{k+2} ≥ ā_k`. -/
theorem tauPlus_conds {κ c ζ : ℝ} {z : Pt} {D : TData} (hD : D.Admissible κ c z ζ) :
    (∀ a, longSide z a ≤ D.tauPlus a) ∧
      ∀ k : Fin 3, 2 * ζ + side z (k + 1) (k + 2) / κ ≤ D.tauPlus (k + 1) + D.tauPlus (k + 2) := by
  refine ⟨fun a => (hD.mu_ge a).trans ((le_max_right _ _).trans (hD.tauPlus_ge a)), fun k => ?_⟩
  have h1 := hD.aPair_ge k
  have h2 := tauBar_add D (k + 1)
  rw [fin3_one_one, fin3_one_two] at h2
  have h3 := (le_max_left _ _).trans (hD.tauPlus_ge (k + 1))
  have h4 := (le_max_left _ _).trans (hD.tauPlus_ge (k + 2))
  linarith

/-- A strip `F_{i,n}` of Lemma 6.1: its radii are above `m_a` and above `ā` of each pair less the
radius at the other vertex. -/
theorem strip_conds {κ c ζ : ℝ} {z : Pt} {D : TData} (hD : D.Admissible κ c z ζ) {i : Fin 3}
    {s : TStrip} (hs : s ∈ D.strips i) :
    (∀ a, longSide z a ≤ s.radii i a) ∧
      ∀ k : Fin 3, 2 * ζ + side z (k + 1) (k + 2) / κ ≤ s.radii i (k + 1) + s.radii i (k + 2) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hD.strip_ok i s hs
  have m1 := le_max_left (D.aPair (i + 2) - s.sLo) (D.mu (i + 1))
  have m2 := le_max_right (D.aPair (i + 2) - s.sLo) (D.mu (i + 1))
  have m3 := le_max_left (D.aPair (i + 1) - s.sLo) (D.mu (i + 2))
  have m4 := le_max_right (D.aPair (i + 1) - s.sLo) (D.mu (i + 2))
  refine ⟨fun a => ?_, fun k => ?_⟩
  · rcases fin3_cases_at i a with rfl | rfl | rfl
    · rw [radii_self]
      exact (hD.mu_ge _).trans h1
    · rw [radii_one]
      exact (hD.mu_ge _).trans (m2.trans h4)
    · rw [radii_two]
      exact (hD.mu_ge _).trans (m4.trans h5)
  · rcases fin3_cases_at i k with rfl | rfl | rfl
    · rw [radii_one, radii_two]
      have ha := hD.aPair_ge k
      have ht : D.tauBar k = (D.aPair (k + 1) + D.aPair (k + 2) - D.aPair k) / 2 := rfl
      linarith
    · rw [fin3_one_one, fin3_one_two, radii_two, radii_self]
      have ha := hD.aPair_ge (i + 1)
      rw [fin3_one_one, fin3_one_two] at ha
      linarith
    · rw [fin3_two_one, fin3_two_two, radii_self, radii_one]
      have ha := hD.aPair_ge (i + 2)
      rw [fin3_two_one, fin3_two_two] at ha
      linarith

/-! ### The scaled and rotated triangle -/

/-- The two marked points of a triangle of size `r`, angle `θ` and shape `z`
(`lintegral_rotScale` with `k = 1`). -/
def V (r θ : ℝ) (z : Pt) : Fin 2 → Pt := ![r • rot θ (1, 0), r • rot θ z]

theorem vert_V (r θ : ℝ) (z : Pt) : vert (V r θ z) = fun a => r • rot θ (triV z a) := by
  rw [rotScale_triV]
  rfl

theorem measurable_V (θ : ℝ) (z : Pt) : Measurable fun r : ℝ => V r θ z := by
  unfold V
  fun_prop

/-- The conditions of the inclusion step, from the unit triangle to the triangle of size `r`. -/
theorem abs_conds {κ c ζ r θ : ℝ} (hκ : 0 < κ) (hr : 0 < r) {z : Pt} {β : Fin 3 → ℝ}
    (h1 : ∀ a, longSide z a ≤ β a)
    (h2 : ∀ k : Fin 3, 2 * ζ + side z (k + 1) (k + 2) / κ ≤ β (k + 1) + β (k + 2)) :
    (∀ a b : Fin 3, a ≠ b →
      euclidDist (r • rot θ (triV z a)) (r • rot θ (triV z b)) ≤ r * β a) ∧
    (∀ a b : Fin 3, a ≠ b → 2 * κ * r * ζ + c ≤
      κ * (r * β a + r * β b) + c - euclidDist (r • rot θ (triV z a)) (r • rot θ (triV z b))) := by
  have hd : ∀ a b : Fin 3,
      euclidDist (r • rot θ (triV z a)) (r • rot θ (triV z b)) = r * side z a b :=
    fun a b => euclidDist_rotScale hr.le θ _ _
  refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
  · rw [hd]
    exact mul_le_mul_of_nonneg_left ((side_le_longSide z hab).trans (h1 a)) hr.le
  · rw [hd]
    have hsum : 2 * κ * ζ + side z a b ≤ κ * (β a + β b) := by
      obtain ⟨k, hk⟩ := fin3_pair hab
      have h := mul_le_mul_of_nonneg_left (h2 k) hκ.le
      rw [mul_add, mul_div_cancel₀ _ hκ.ne'] at h
      rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · linarith
      · rw [side_symm]
        linarith
    nlinarith [mul_le_mul_of_nonneg_left hsum hr.le]

/-- Shapes below the first axis: the triangle of `(z.1, |z.2|)` is the reflection. -/
theorem triV_abs_eq {z : Pt} (h : z.2 < 0) (a : Fin 3) :
    triV (z.1, |z.2|) a = ((triV z a).1, -(triV z a).2) := by
  rw [abs_of_neg h, ← triV_reflect]

theorem side_abs (z : Pt) (a b : Fin 3) : side (z.1, |z.2|) a b = side z a b := by
  rcases le_or_gt 0 z.2 with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, side_reflect]

theorem longSide_abs (z : Pt) (a : Fin 3) : longSide (z.1, |z.2|) a = longSide z a := by
  simp only [longSide, side_abs]

theorem unionArea_abs (z : Pt) (ρ : Fin 3 → ℝ) :
    unionArea (triV (z.1, |z.2|)) ρ = unionArea (triV z) ρ := by
  rcases le_or_gt 0 z.2 with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, ← triV_reflect, unionArea_reflect]

theorem ring_abs (z : Pt) (i : Fin 3) (s s' b b' : ℝ) :
    area (annulus (triV (z.1, |z.2|) i) s s' \
        (cdisk (triV (z.1, |z.2|) (i + 1)) b ∪ cdisk (triV (z.1, |z.2|) (i + 2)) b')) =
      area (annulus (triV z i) s s' \ (cdisk (triV z (i + 1)) b ∪ cdisk (triV z (i + 2)) b')) := by
  rcases le_or_gt 0 z.2 with h | h
  · rw [abs_of_nonneg h]
  · rw [triV_abs_eq h, triV_abs_eq h, triV_abs_eq h, area_ring_reflect]

/-! ### The plane sets of the pieces -/

/-- The union of the disks of radii `r β_a` around the points `P a`. -/
def boxSet (P : Fin 3 → Pt) (r : ℝ) (β : Fin 3 → ℝ) : Set Pt := ⋃ a, cdisk (P a) (r * β a)

theorem cdisk_mono (p : Pt) {ρ ρ' : ℝ} (h : ρ ≤ ρ') : cdisk p ρ ⊆ cdisk p ρ' :=
  fun _ hq => le_trans hq h

theorem boxSet_three (P : Fin 3 → Pt) (r : ℝ) (β : Fin 3 → ℝ) (i : Fin 3) :
    boxSet P r β = cdisk (P i) (r * β i) ∪ cdisk (P (i + 1)) (r * β (i + 1)) ∪
      cdisk (P (i + 2)) (r * β (i + 2)) := by
  ext q
  simp only [boxSet, mem_iUnion, mem_union]
  constructor
  · rintro ⟨a, ha⟩
    rcases fin3_cases_at i a with rfl | rfl | rfl
    · exact Or.inl (Or.inl ha)
    · exact Or.inl (Or.inr ha)
    · exact Or.inr ha
  · rintro ((h | h) | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem measurableSet_annulus (p : Pt) (s s' : ℝ) : MeasurableSet (annulus p s s') := by
  have hm : Measurable fun q : Pt => euclidDist q p :=
    (BHHBounds.continuous_euclidDist.comp (continuous_id.prodMk continuous_const)).measurable
  rw [show annulus p s s' = {q | s < euclidDist q p} ∩ {q | euclidDist q p ≤ s'} from rfl]
  exact (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

/-- The ring of a strip outside the other two disks: the set by which the union with radius
`s_{i,n-1}` at `v_i` exceeds the union with radius `s_{i,n}` (proof of Lemma 6.1, paper:776). -/
def ringSet (P : Fin 3 → Pt) (r : ℝ) (i : Fin 3) (s : TStrip) : Set Pt :=
  annulus (P i) (r * s.sLo) (r * s.sHi) \
    (cdisk (P (i + 1)) (r * s.b1) ∪ cdisk (P (i + 2)) (r * s.b2))

theorem boxSet_hiRadii (P : Fin 3 → Pt) {r : ℝ} (hr : 0 < r) (i : Fin 3) {s : TStrip}
    (h : s.sLo ≤ s.sHi) :
    boxSet P r (hiRadii i s) = boxSet P r (s.radii i) ∪ ringSet P r i s := by
  rw [boxSet_three P r (hiRadii i s) i, boxSet_three P r (s.radii i) i, hiRadii_self,
    hiRadii_one, hiRadii_two, radii_self, radii_one, radii_two]
  have hle : r * s.sLo ≤ r * s.sHi := mul_le_mul_of_nonneg_left h hr.le
  ext q
  simp only [ringSet, mem_union, Set.mem_sdiff, cdisk, annulus, mem_ofPred_eq]
  constructor
  · rintro ((h1 | h1) | h1)
    · by_cases h0 : euclidDist q (P i) ≤ r * s.sLo
      · exact Or.inl (Or.inl (Or.inl h0))
      · by_cases hb : euclidDist q (P (i + 1)) ≤ r * s.b1 ∨ euclidDist q (P (i + 2)) ≤ r * s.b2
        · rcases hb with hb | hb
          · exact Or.inl (Or.inl (Or.inr hb))
          · exact Or.inl (Or.inr hb)
        · exact Or.inr ⟨⟨not_le.mp h0, h1⟩, hb⟩
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h1)
  · rintro (((h1 | h1) | h1) | ⟨⟨-, h1⟩, -⟩)
    · exact Or.inl (Or.inl (h1.trans hle))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1
    · exact Or.inl (Or.inl h1)

theorem disjoint_boxSet_ringSet (P : Fin 3 → Pt) (r : ℝ) (i : Fin 3) (s : TStrip) :
    Disjoint (boxSet P r (s.radii i)) (ringSet P r i s) := by
  rw [boxSet_three P r (s.radii i) i, radii_self, radii_one, radii_two]
  refine Set.disjoint_left.mpr fun q hq hR => ?_
  obtain ⟨⟨h1, -⟩, h2⟩ := hR
  rcases hq with (hq | hq) | hq
  · exact absurd hq (not_le.mpr h1)
  · exact h2 (Or.inl hq)
  · exact h2 (Or.inr hq)

theorem measurableSet_ringSet (P : Fin 3 → Pt) (r : ℝ) (i : Fin 3) (s : TStrip) :
    MeasurableSet (ringSet P r i s) :=
  (measurableSet_annulus _ _ _).diff ((measurableSet_cdisk _ _).union (measurableSet_cdisk _ _))

/-- The area of the larger union is the area of the smaller one plus the ring area. -/
theorem area_boxSet_hiRadii (P : Fin 3 → Pt) {r : ℝ} (hr : 0 < r) (i : Fin 3) {s : TStrip}
    (h : s.sLo ≤ s.sHi) :
    area (boxSet P r (hiRadii i s)) = area (boxSet P r (s.radii i)) + area (ringSet P r i s) := by
  have hR : volume (ringSet P r i s) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cdisk_ne_top (P i) (r * s.sHi))
      (measure_mono fun q hq => hq.1.2)
  have hU : volume (boxSet P r (s.radii i)) ≠ ∞ := volume_iUnion_cdisk_ne_top _ _
  unfold area
  rw [boxSet_hiRadii P hr i h, measure_union (disjoint_boxSet_ringSet P r i s)
    (measurableSet_ringSet P r i s), ENNReal.toReal_add hU hR]

/-! ### The pieces as events of the free points -/

theorem avoid_of_mem_voidT {n m : ℕ} {P : Fin 3 → Pt} {r : ℝ} {β : Fin 3 → ℝ}
    {w : Fin m → Tor} (hw : w ∈ voidT n m (boxSet P r β)) (q : Fin m) (a : Fin 3) {ρ : ℝ}
    (hρ : ρ ≤ r * β a) : w q ∉ torImage n (cdisk (P a) ρ) := fun h =>
  hw q (image_mono (fun _ hp => mem_iUnion.mpr ⟨a, cdisk_mono (P a) hρ hp⟩) h)

/-- A configuration of a strip event has a free point in the disk of radius `r s_{i,n-1}` around
`v_i`. -/
theorem hit_of_mem_strip {n m : ℕ} {P : Fin 3 → Pt} {r : ℝ} {i : Fin 3} {s : TStrip}
    {w : Fin m → Tor}
    (hw : w ∈ voidT n m (boxSet P r (s.radii i)) \ voidT n m (boxSet P r (hiRadii i s))) :
    ∃ q, w q ∈ torImage n (cdisk (P i) (r * s.sHi)) := by
  obtain ⟨h1, h2⟩ := hw
  simp only [voidT, mem_ofPred_eq, not_forall, not_not] at h2
  obtain ⟨q, p, hp, hpq⟩ := h2
  obtain ⟨a, ha⟩ := mem_iUnion.mp hp
  by_cases hai : a = i
  · subst hai
    rw [hiRadii_self] at ha
    exact ⟨q, p, ha, hpq⟩
  · rw [hiRadii_of_ne hai] at ha
    exact absurd ⟨p, mem_iUnion.mpr ⟨a, ha⟩, hpq⟩ (h1 q)

theorem disjoint_box_strip {n m : ℕ} {P : Fin 3 → Pt} {r : ℝ} (hr : 0 < r) {τ : Fin 3 → ℝ}
    {i : Fin 3} {s : TStrip} (h : s.sHi ≤ τ i) :
    Disjoint (voidT n m (boxSet P r τ))
      (voidT n m (boxSet P r (s.radii i)) \ voidT n m (boxSet P r (hiRadii i s))) := by
  refine Set.disjoint_left.mpr fun w hA hF => ?_
  obtain ⟨q, hq⟩ := hit_of_mem_strip hF
  exact avoid_of_mem_voidT hA q i (mul_le_mul_of_nonneg_left h hr.le) hq

theorem disjoint_strip_strip {n m : ℕ} {P : Fin 3 → Pt} {r : ℝ} (hr : 0 < r) {i j : Fin 3}
    {s s' : TStrip} (h : s'.sHi ≤ s.radii i j) :
    Disjoint (voidT n m (boxSet P r (s.radii i)) \ voidT n m (boxSet P r (hiRadii i s)))
      (voidT n m (boxSet P r (s'.radii j)) \ voidT n m (boxSet P r (hiRadii j s'))) := by
  refine Set.disjoint_left.mpr fun w h1 h2 => ?_
  obtain ⟨q, hq⟩ := hit_of_mem_strip h2
  exact avoid_of_mem_voidT h1.1 q j (mul_le_mul_of_nonneg_left h hr.le) hq

theorem Ioc_disjoint_cases {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    (h : Disjoint (Ioc a b) (Ioc c d)) : b ≤ c ∨ d ≤ a := by
  rw [Set.Ioc_disjoint_Ioc] at h
  by_contra hc
  obtain ⟨h1, h2⟩ := not_or.mp hc
  have : max a c < min b d := max_lt (lt_min hab (not_le.mp h2)) (lt_min (not_le.mp h1) hcd)
  exact absurd h (not_le.mpr this)

/-! ### The Poisson values -/

/-- The Poisson value `e^{-r²U}(1 - e^{-r²Δ})` of a strip at size `r` (paper:892). -/
def gS (r : ℝ) (s : TStrip) : ℝ :=
  Real.exp (-(r ^ 2 * s.Ubar)) * (1 - Real.exp (-(r ^ 2 * s.Dlow)))

/-- The lower bound (6.3) of the probability of `E_x` at size `r` (paper:892), for the bounds
`Ū⁺`, `Ū_{i,n}`, `Δ_{i,n}` of the data. -/
def hval (D : TData) (r : ℝ) : ℝ :=
  Real.exp (-(r ^ 2 * D.Uplus)) + ∑ i, ((D.strips i).map (gS r)).sum

theorem ofReal_list_sum_le {ι : Type*} (L : List ι) (f : ι → ℝ) :
    ENNReal.ofReal (L.map f).sum ≤ (L.map fun a => ENNReal.ofReal (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    exact ENNReal.ofReal_add_le.trans (by gcongr)

theorem exp_mul_le_exp_sub {a b A B : ℝ} (hA : A ≤ a) (hB : b ≤ B) (hb : 0 ≤ b) :
    Real.exp (-a) * (1 - Real.exp (-b)) ≤ Real.exp (-A) - Real.exp (-(A + B)) := by
  have e : Real.exp (-A) - Real.exp (-(A + B)) = Real.exp (-A) * (1 - Real.exp (-B)) := by
    rw [neg_add, Real.exp_add]
    ring
  rw [e]
  refine mul_le_mul (Real.exp_le_exp.mpr (by linarith)) ?_ ?_ (Real.exp_pos _).le
  · linarith [Real.exp_le_exp.mpr (neg_le_neg hB)]
  · linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hb)]

/-! ### The pointwise bound of the lower limit -/

/-- **The pieces of Lemma 6.1 at the marked triangle** (proof of Proposition 6.5, paper:886-895):
for admissible data at the shape `(z.1, |z.2|)` and the level `ζ`, the lower limit of the
conditional probabilities at the level `2κrζ + c` is at least the Poisson value `hval D r` of the
box and the strips scaled by `r`. -/
theorem ofReal_hval_le_closedLam {κ c : ℝ} (hκ : 0 < κ) {r θ ζ : ℝ} (hr : 0 < r) {z : Pt}
    (hz : z ∈ shapeS) {D : TData} (hD : D.Admissible κ c (z.1, |z.2|) ζ) :
    ENNReal.ofReal (hval D r) ≤ closedLam κ c (V r θ z) (2 * κ * r * ζ + c) := by
  set P : Fin 3 → Pt := fun a => r • rot θ (triV z a) with hPdef
  set y := 2 * κ * r * ζ + c with hy
  set E : ℕ → ∀ m : ℕ, Set (Fin m → Tor) := fun _ m =>
    {w | (marked (2 + m + 1) (V r θ z) w, y) ∈ closedEv κ c (2 + m + 1) (stdTuple 2 m)}
    with hE
  have hP : vert (V r θ z) = P := vert_V r θ z
  have hv : V r θ z ∈ sorted3 := (rotScale_mem_sorted3 hr θ z).mpr hz
  -- the inclusion step for radii given on the unit triangle of the data
  have hconv : ∀ β : Fin 3 → ℝ, (∀ a, longSide (z.1, |z.2|) a ≤ β a) →
      (∀ k : Fin 3, 2 * ζ + side (z.1, |z.2|) (k + 1) (k + 2) / κ ≤ β (k + 1) + β (k + 2)) →
      ∀ᶠ m : ℕ in atTop, voidT (2 + m + 1) m (boxSet P r β) ⊆ E 0 m := by
    intro β h1 h2
    simp only [longSide_abs, side_abs] at h1 h2
    obtain ⟨hb1, hb2⟩ := abs_conds (c := c) (θ := θ) hκ hr h1 h2
    have h := eventually_voidT_subset (c := c) hκ hv (y := y) (β := fun a => r * β a)
      (by rw [hP]; exact hb1) (by rw [hP]; exact hb2)
    rw [hP] at h
    exact h
  have hA := hconv D.tauPlus (tauPlus_conds hD).1 (tauPlus_conds hD).2
  have hS : ∀ᶠ m : ℕ in atTop, ∀ i, ∀ s ∈ D.strips i,
      voidT (2 + m + 1) m (boxSet P r (s.radii i)) ⊆ E 0 m :=
    eventually_all.mpr fun i => (eventually_all_finite (D.strips i).finite_toSet).mpr
      fun s hs => hconv (s.radii i) (strip_conds hD hs).1 (strip_conds hD hs).2
  have hmS : ∀ᶠ m : ℕ in atTop, ∀ i, ∀ s ∈ D.strips i,
      MeasurableSet (voidT (2 + m + 1) m (boxSet P r (s.radii i))) ∧
        MeasurableSet (voidT (2 + m + 1) m (boxSet P r (hiRadii i s))) :=
    eventually_all.mpr fun i => (eventually_all_finite (D.strips i).finite_toSet).mpr
      fun s _ => (eventually_measurableSet_voidT (measurableSet_iUnion_cdisk P _)
        (isBounded_iUnion_cdisk P _)).and (eventually_measurableSet_voidT
          (measurableSet_iUnion_cdisk P _) (isBounded_iUnion_cdisk P _))
  -- the measure of the event is at least the sum over the pieces
  have hbound : ∀ᶠ m : ℕ in atTop,
      torPi m (voidT (2 + m + 1) m (boxSet P r D.tauPlus)) +
        ∑ i, ((D.strips i).map fun s =>
          torPi m (voidT (2 + m + 1) m (boxSet P r (s.radii i))) -
            torPi m (voidT (2 + m + 1) m (boxSet P r (hiRadii i s)))).sum ≤
        closedP κ c m (V r θ z) y := by
    filter_upwards [hA, hS, hmS] with m hAm hSm hmSm
    have hpieces := measure_pieces_le (torPi m) (E := E 0 m)
      (A := voidT (2 + m + 1) m (boxSet P r D.tauPlus)) (L := D.strips)
      (F := fun i s => voidT (2 + m + 1) m (boxSet P r (s.radii i)) \
        voidT (2 + m + 1) m (boxSet P r (hiRadii i s)))
      (fun i s hs => (hmSm i s hs).1.diff (hmSm i s hs).2) hAm
      (fun i s hs => sdiff_subset.trans (hSm i s hs))
      (fun i s hs => disjoint_box_strip hr
        ((hD.strip_ok i s hs).2.2.1.trans ((le_max_left _ _).trans (hD.tauPlus_ge i))))
      (fun i j hij s hs s' hs' => disjoint_strip_strip hr
        ((hD.strip_ok j s' hs').2.2.1.trans (tauBar_le_radii hD hs (Ne.symm hij))))
      (fun i => (hD.strip_disj i).imp_of_mem fun {s s'} hs hs' hss' => by
        obtain ⟨-, h2, -⟩ := hD.strip_ok i s hs
        obtain ⟨-, h2', -⟩ := hD.strip_ok i s' hs'
        rcases Ioc_disjoint_cases h2 h2' hss' with h | h
        · exact (disjoint_strip_strip hr (by rw [radii_self]; exact h)).symm
        · exact disjoint_strip_strip hr (by rw [radii_self]; exact h))
    refine le_trans ?_ hpieces
    gcongr with i
    exact List.sum_le_sum fun s _ => le_measure_sdiff
  -- the limit of the sum over the pieces
  have hlim : Tendsto (fun m : ℕ =>
      torPi m (voidT (2 + m + 1) m (boxSet P r D.tauPlus)) +
        ∑ i, ((D.strips i).map fun s =>
          torPi m (voidT (2 + m + 1) m (boxSet P r (s.radii i))) -
            torPi m (voidT (2 + m + 1) m (boxSet P r (hiRadii i s)))).sum) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-area (boxSet P r D.tauPlus))) +
        ∑ i, ((D.strips i).map fun s =>
          ENNReal.ofReal (Real.exp (-area (boxSet P r (s.radii i)))) -
            ENNReal.ofReal (Real.exp (-area (boxSet P r (hiRadii i s))))).sum)) := by
    refine (tendsto_voidT (measurableSet_iUnion_cdisk _ _) (isBounded_iUnion_cdisk _ _)).add ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    refine tendsto_list_sum _ fun s _ => ?_
    exact ENNReal.Tendsto.sub
      (tendsto_voidT (measurableSet_iUnion_cdisk _ _) (isBounded_iUnion_cdisk _ _))
      (tendsto_voidT (measurableSet_iUnion_cdisk _ _) (isBounded_iUnion_cdisk _ _))
      (Or.inl ENNReal.ofReal_ne_top)
  -- the limit is at least the Poisson value of the data
  have hareaA : area (boxSet P r D.tauPlus) ≤ r ^ 2 * D.Uplus := by
    have h : area (boxSet P r D.tauPlus) = r ^ 2 * unionArea (triV z) D.tauPlus :=
      unionArea_rotScale θ hr (triV z) D.tauPlus
    rw [h, ← unionArea_abs]
    exact mul_le_mul_of_nonneg_left hD.Uplus_ge (sq_nonneg r)
  have hstrip : ∀ i, ∀ s ∈ D.strips i, gS r s ≤
      Real.exp (-area (boxSet P r (s.radii i))) - Real.exp (-area (boxSet P r (hiRadii i s))) := by
    intro i s hs
    obtain ⟨-, h2, -, -, -, h6, h7, h8⟩ := hD.strip_ok i s hs
    have hU : area (boxSet P r (s.radii i)) ≤ r ^ 2 * s.Ubar := by
      have h : area (boxSet P r (s.radii i)) = r ^ 2 * unionArea (triV z) (s.radii i) :=
        unionArea_rotScale θ hr (triV z) (s.radii i)
      rw [h, ← unionArea_abs]
      exact mul_le_mul_of_nonneg_left h6 (sq_nonneg r)
    have hR : r ^ 2 * s.Dlow ≤ area (ringSet P r i s) := by
      have h : area (ringSet P r i s) = r ^ 2 * area (annulus (triV z i) s.sLo s.sHi \
          (cdisk (triV z (i + 1)) s.b1 ∪ cdisk (triV z (i + 2)) s.b2)) :=
        area_ring_rotScale θ hr _ _ _ _ _ _ _
      rw [h, ← ring_abs]
      exact mul_le_mul_of_nonneg_left h8 (sq_nonneg r)
    rw [area_boxSet_hiRadii P hr i h2.le]
    exact exp_mul_le_exp_sub hU hR (mul_nonneg (sq_nonneg r) h7)
  have hcmp : ENNReal.ofReal (hval D r) ≤
      ENNReal.ofReal (Real.exp (-area (boxSet P r D.tauPlus))) +
        ∑ i, ((D.strips i).map fun s =>
          ENNReal.ofReal (Real.exp (-area (boxSet P r (s.radii i)))) -
            ENNReal.ofReal (Real.exp (-area (boxSet P r (hiRadii i s))))).sum := by
    unfold hval
    refine ENNReal.ofReal_add_le.trans (add_le_add ?_ ?_)
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith))
    · rw [ENNReal.ofReal_sum_of_nonneg fun i _ => List.sum_nonneg fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        have h7 := (hD.strip_ok i s hs).2.2.2.2.2.2.1
        exact mul_nonneg (Real.exp_pos _).le (by
          linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg r) h7))])]
      refine Finset.sum_le_sum fun i _ => (ofReal_list_sum_le _ _).trans ?_
      refine List.sum_le_sum fun s hs => ?_
      rw [← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal (hstrip i s hs)
  calc ENNReal.ofReal (hval D r) ≤ _ := hcmp
    _ = liminf _ atTop := hlim.liminf_eq.symm
    _ ≤ closedLam κ c (V r θ z) y := liminf_le_liminf hbound

end WP_T3

end

end TSPConstant
