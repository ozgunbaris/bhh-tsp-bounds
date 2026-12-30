/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 8: the law of a younger cell given an older
one, and of finitely many coordinates of a product measure (part of item B2 of RECORD.md
Section 5.2).

* `heightClassLaw_hCell`: under the law of a height given its cell `b` of a grid `G`, the cell of a
  finer grid `G'` (every cell of `G'` inside one cell of `G`) is `b'` with probability
  `p(b') / p(b)` if `b' ⊆ b` and `0` otherwise; `gapClassLaw_gCell` for the gaps.
* `pi_setOf_forall`: under a product of probability measures, the event that the coordinates
  `ι i` (`ι` injective) lie in sets `S i` has probability `∏ μ (ι i) (S i)`.
* `trivGrid` has one cell of probability `1`.
-/
import TSPConstant3.Upper.Y1.History

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

namespace Y1

/-- The heights of a cell of a grid lie in `[0, h)`. -/
theorem heightSet_subset_Ico (G : StripGrid) (b : Fin G.Ny) : G.heightSet b ⊆ Set.Ico 0 G.h := by
  rw [← WP_U1.iUnion_heightSet G]
  exact Set.subset_iUnion (G.heightSet) b

/-- The gaps of a cell of a grid are nonnegative. -/
theorem gapSet_subset_Ici' (G : StripGrid) (a : Fin G.Ng) : G.gapSet a ⊆ Set.Ici 0 := by
  rw [← WP_U1.iUnion_gapSet G]
  exact Set.subset_iUnion (G.gapSet) a

open Classical in
/-- **The law of a finer height cell.** -/
theorem heightClassLaw_hCell {G G' : StripGrid} (hh : G'.h = G.h)
    (href : ∀ b' : Fin G'.Ny, ∃ c : Fin G.Ny, G'.heightSet b' ⊆ G.heightSet c)
    (b : Fin G.Ny) (b' : Fin G'.Ny) :
    G.heightClassLaw b {z | hCell G' z = b'} =
      ENNReal.ofReal (if G'.heightSet b' ⊆ G.heightSet b then G'.pHeight b' / G.pHeight b else 0) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hset : G.heightSet b ∩ {z | hCell G' z = b'} = G.heightSet b ∩ G'.heightSet b' := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hz, hc⟩
      have hz' : z ∈ ⋃ b'', G'.heightSet b'' := by
        rw [WP_U1.iUnion_heightSet G', hh]
        exact heightSet_subset_Ico G b hz
      obtain ⟨b'', hb''⟩ := Set.mem_iUnion.mp hz'
      have := hCell_eq_of_subset (subset_refl _) hb''
      rw [this] at hc
      rw [← hc]
      exact ⟨hz, hb''⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, hCell_eq_of_subset (subset_refl _) hz'⟩
  unfold StripGrid.heightClassLaw
  rw [cond_apply (WP_U3.measurableSet_heightSet G b), hset]
  have hpos : 0 < G.pHeight b := by
    rw [WP_U1.pHeight_eq]
    exact div_pos (sub_pos.mpr (G.t_strictMono Fin.castSucc_lt_succ)) G.h_pos
  have hne : G.heightLaw (G.heightSet b) ≠ 0 := by
    intro h0
    unfold StripGrid.pHeight at hpos
    rw [h0] at hpos
    simp at hpos
  have hlaw : G'.heightLaw = G.heightLaw := heightLaw_congr hh
  split_ifs with hsub
  · rw [Set.inter_eq_right.mpr hsub]
    have h1 : G'.pHeight b' = (G.heightLaw (G'.heightSet b')).toReal := by
      unfold StripGrid.pHeight
      rw [hlaw]
    have h2 : G.pHeight b = (G.heightLaw (G.heightSet b)).toReal := rfl
    rw [h1, ENNReal.ofReal_div_of_pos hpos, h2, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.div_eq_inv_mul]
  · obtain ⟨c, hc⟩ := href b'
    have hcb : c ≠ b := fun h => hsub (h ▸ hc)
    have hdis : G.heightSet b ∩ G'.heightSet b' = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      exact Set.disjoint_left.mp (WP_U1.heightSet_disjoint G hcb) (hc hz.2) hz.1
    rw [hdis, measure_empty, mul_zero, ENNReal.ofReal_zero]

open Classical in
/-- **The law of a finer gap cell.** -/
theorem gapClassLaw_gCell {G G' : StripGrid} (hh : G'.h = G.h)
    (href : ∀ a' : Fin G'.Ng, ∃ c : Fin G.Ng, G'.gapSet a' ⊆ G.gapSet c)
    (a : Fin G.Ng) (a' : Fin G'.Ng) :
    G.gapClassLaw a {z | gCell G' z = a'} =
      ENNReal.ofReal (if G'.gapSet a' ⊆ G.gapSet a then G'.pGap a' / G.pGap a else 0) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have hset : G.gapSet a ∩ {z | gCell G' z = a'} = G.gapSet a ∩ G'.gapSet a' := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hz, hc⟩
      have hz' : z ∈ ⋃ a'', G'.gapSet a'' := by
        rw [WP_U1.iUnion_gapSet G']
        exact gapSet_subset_Ici' G a hz
      obtain ⟨a'', ha''⟩ := Set.mem_iUnion.mp hz'
      have := gCell_eq_of_subset (subset_refl _) ha''
      rw [this] at hc
      rw [← hc]
      exact ⟨hz, ha''⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨hz, gCell_eq_of_subset (subset_refl _) hz'⟩
  unfold StripGrid.gapClassLaw
  rw [cond_apply (WP_U1.measurableSet_gapSet G a), hset]
  have hpos := WP_U1.pGap_pos G a
  have hlaw : G'.gapLaw = G.gapLaw := gapLaw_congr hh
  split_ifs with hsub
  · rw [Set.inter_eq_right.mpr hsub]
    have h1 : G'.pGap a' = (G.gapLaw (G'.gapSet a')).toReal := by
      unfold StripGrid.pGap
      rw [hlaw]
    have h2 : G.pGap a = (G.gapLaw (G.gapSet a)).toReal := rfl
    rw [h1, ENNReal.ofReal_div_of_pos hpos, h2, ENNReal.ofReal_toReal (measure_ne_top _ _),
      ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.div_eq_inv_mul]
  · obtain ⟨c, hc⟩ := href a'
    have hca : c ≠ a := fun h => hsub (h ▸ hc)
    have hdis : G.gapSet a ∩ G'.gapSet a' = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun z hz => ?_
      exact Set.disjoint_left.mp (WP_U1.gapSet_disjoint G hca) (hc hz.2) hz.1
    rw [hdis, measure_empty, mul_zero, ENNReal.ofReal_zero]

/-! ## The one-cell grid -/

theorem trivGrid_heightSet (h : ℝ) (hh : 0 < h) (b : Fin (trivGrid h hh).Ny) :
    (trivGrid h hh).heightSet b = Set.Ico 0 h := by
  have hb : b.val = 0 := by have := b.isLt; change b.val < 1 at this; omega
  unfold StripGrid.heightSet
  have h1 : (trivGrid h hh).t b.castSucc = 0 := by
    change (if (Fin.castSucc b).val = 0 then (0 : ℝ) else h) = 0
    simp [hb]
  have h2 : (trivGrid h hh).t b.succ = h := by
    change (if (Fin.succ b).val = 0 then (0 : ℝ) else h) = h
    simp
  rw [h1, h2]

theorem trivGrid_gapSet (h : ℝ) (hh : 0 < h) (a : Fin (trivGrid h hh).Ng) :
    (trivGrid h hh).gapSet a = Set.Ici 0 := by
  have ha : a.val = 0 := by have := a.isLt; change a.val < 1 at this; omega
  unfold StripGrid.gapSet
  have h1 : ¬ (a.val + 1 < (trivGrid h hh).Ng) := by change ¬ (a.val + 1 < 1); omega
  rw [dif_neg h1]
  rfl

/-- Every grid of height `h` refines the one-cell grid. -/
theorem trivGrid_refY (G : StripGrid) (hh : 0 < G.h) (b' : Fin G.Ny) :
    ∃ c : Fin (trivGrid G.h hh).Ny, G.heightSet b' ⊆ (trivGrid G.h hh).heightSet c :=
  ⟨⟨0, Nat.one_pos⟩, by rw [trivGrid_heightSet]; exact heightSet_subset_Ico G b'⟩

theorem trivGrid_refG (G : StripGrid) (hh : 0 < G.h) (a' : Fin G.Ng) :
    ∃ c : Fin (trivGrid G.h hh).Ng, G.gapSet a' ⊆ (trivGrid G.h hh).gapSet c :=
  ⟨⟨0, Nat.one_pos⟩, by rw [trivGrid_gapSet]; exact gapSet_subset_Ici' G a'⟩

theorem trivGrid_pHeight (h : ℝ) (hh : 0 < h) (b : Fin (trivGrid h hh).Ny) :
    (trivGrid h hh).pHeight b = 1 := by
  have := WP_U1.isProbabilityMeasure_heightLaw (trivGrid h hh)
  have hsum := WP_U1.sum_pHeight (trivGrid h hh)
  have : (Finset.univ : Finset (Fin (trivGrid h hh).Ny)) = {b} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have h1 : x.val < 1 := x.isLt; have h2 : b.val < 1 := b.isLt; omega)
  rw [this, Finset.sum_singleton] at hsum
  exact hsum

theorem trivGrid_pGap (h : ℝ) (hh : 0 < h) (a : Fin (trivGrid h hh).Ng) :
    (trivGrid h hh).pGap a = 1 := by
  have hsum := WP_U1.sum_pGap (trivGrid h hh)
  have : (Finset.univ : Finset (Fin (trivGrid h hh).Ng)) = {a} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Fin.ext (by have h1 : x.val < 1 := x.isLt; have h2 : a.val < 1 := a.isLt; omega)
  rw [this, Finset.sum_singleton] at hsum
  exact hsum

/-! ## Finitely many coordinates of a product measure -/

/-- Under a product of probability measures, the coordinates `ι i` (`ι` injective) lie in the sets
`S i` with probability `∏ μ (ι i) (S i)`. -/
theorem pi_setOf_forall {K m : ℕ} (μ : Fin K → Measure ℝ) [∀ l, IsProbabilityMeasure (μ l)]
    (ι : Fin m → Fin K) (hι : Function.Injective ι) (S : Fin m → Set ℝ) :
    Measure.pi μ {x | ∀ i, x (ι i) ∈ S i} = ∏ i, μ (ι i) (S i) := by
  classical
  set T : Fin K → Set ℝ := fun l => if h : ∃ i, ι i = l then S h.choose else univ with hT
  have hTι : ∀ i, T (ι i) = S i := by
    intro i
    have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    rw [hT]
    dsimp only
    rw [dif_pos h, hι h.choose_spec]
  have hset : {x : Fin K → ℝ | ∀ i, x (ι i) ∈ S i} = Set.pi univ T := by
    ext x
    simp only [Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro hx l
      by_cases h : ∃ i, ι i = l
      · obtain ⟨i, rfl⟩ := h
        rw [hTι]
        exact hx i
      · rw [hT]
        dsimp only
        rw [dif_neg h]
        exact Set.mem_univ _
    · intro hx i
      have := hx (ι i)
      rwa [hTι] at this
  rw [hset, Measure.pi_pi]
  rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.image ι)) (fun l _ hl => by
    have h : ¬∃ i, ι i = l := fun ⟨i, hi⟩ => hl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, hi⟩)
    rw [hT]
    dsimp only
    rw [dif_neg h, measure_univ])]
  rw [Finset.prod_image fun i _ j _ hij => hι hij]
  exact Finset.prod_congr rfl fun i _ => by rw [hTι]

end Y1

end

end TSPConstant3
