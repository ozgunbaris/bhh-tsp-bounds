/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 6: cell words with a grid for every variable
(shared by items B2 and B3 of RECORD.md Section 5.2).

* `cellMeasure GgL GyL gc hc`: the law of a finite strip given the cells `gc l` of the gaps and
  `hc k` of the heights, each in its own grid (the product of the cell laws).
* `lintegral_stripMeasure_cells`: the law of a finite strip is the mixture of these laws over the
  cell words, with the weights `∏ p(gc l) ∏ p(hc k)` (phase 1's `lintegral_stripMeasure` for one
  grid; `WP_U1.pi_eq_sum_smul_pi` allows a partition per coordinate).
* `ae_cellMeasure_mem`: under `cellMeasure`, every variable lies in its cell.
* `RevGrids.refY_le`, `refG_le`: (R1) iterated, every cell of an older age lies in one cell of a
  younger age; `hCell_eq_of_subset`: then the younger cell of a point is determined by its older
  cell.
-/
import TSPConstant3.Upper.Y1.Strip
import TSPConstant.Upper.Spur.StripSpur.Main

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

namespace Y1

/-! ## Mixtures over cell words with a grid per variable -/

/-- The law of a finite strip with `K` gaps given a cell of every gap and height, each variable in
its own grid. -/
def cellMeasure {K : ℕ} (GgL : Fin K → StripGrid) (GyL : Fin (K + 1) → StripGrid)
    (gc : (l : Fin K) → Fin (GgL l).Ng) (hc : (k : Fin (K + 1)) → Fin (GyL k).Ny) :
    Measure ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) :=
  (Measure.pi fun l => (GgL l).gapClassLaw (gc l)).prod
    (Measure.pi fun k => (GyL k).heightClassLaw (hc k))

instance isProbabilityMeasure_cellMeasure {K : ℕ} (GgL : Fin K → StripGrid)
    (GyL : Fin (K + 1) → StripGrid) (gc : (l : Fin K) → Fin (GgL l).Ng)
    (hc : (k : Fin (K + 1)) → Fin (GyL k).Ny) : IsProbabilityMeasure (cellMeasure GgL GyL gc hc) := by
  have : ∀ l, IsProbabilityMeasure ((GgL l).gapClassLaw (gc l)) := fun l =>
    WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : ∀ k, IsProbabilityMeasure ((GyL k).heightClassLaw (hc k)) := fun k =>
    WP_U1.isProbabilityMeasure_heightClassLaw _ _
  unfold cellMeasure
  infer_instance

/-- **The strip law as a mixture over cell words** with a grid per variable (all of height `h`). -/
theorem lintegral_stripMeasure_cells (G : StripGrid) {K : ℕ} (GgL : Fin K → StripGrid)
    (GyL : Fin (K + 1) → StripGrid) (hg : ∀ l, (GgL l).h = G.h) (hy : ∀ k, (GyL k).h = G.h)
    (F : (Fin K → ℝ) × (Fin (K + 1) → ℝ) → ℝ≥0∞) :
    ∫⁻ p, F p ∂(WP_U3.stripMeasure G K) =
      ∑ gc : (l : Fin K) → Fin (GgL l).Ng, ∑ hc : (k : Fin (K + 1)) → Fin (GyL k).Ny,
        ENNReal.ofReal ((∏ l, (GgL l).pGap (gc l)) * ∏ k, (GyL k).pHeight (hc k)) *
          ∫⁻ p, F p ∂(cellMeasure GgL GyL gc hc) := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have : ∀ l a, IsProbabilityMeasure ((GgL l).gapClassLaw a) := fun l a =>
    WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : ∀ k b, IsProbabilityMeasure ((GyL k).heightClassLaw b) := fun k b =>
    WP_U1.isProbabilityMeasure_heightClassLaw _ _
  have hP : Measure.pi (fun _ : Fin K => G.gapLaw) = ∑ gc : (l : Fin K) → Fin (GgL l).Ng,
      (∏ l, (GgL l).gapLaw ((GgL l).gapSet (gc l))) •
        Measure.pi fun l => (GgL l).gapClassLaw (gc l) :=
    WP_U1.pi_eq_sum_smul_pi (n := fun l => (GgL l).Ng) (fun _ => G.gapLaw)
      (fun l a => (GgL l).gapLaw ((GgL l).gapSet a)) (fun l a => (GgL l).gapClassLaw a)
      fun l => by rw [gapLaw_congr (hg l).symm]; exact WP_U1.gapLaw_eq_sum (GgL l)
  have hH : Measure.pi (fun _ : Fin (K + 1) => G.heightLaw) =
      ∑ hc : (k : Fin (K + 1)) → Fin (GyL k).Ny,
        (∏ k, (GyL k).heightLaw ((GyL k).heightSet (hc k))) •
          Measure.pi fun k => (GyL k).heightClassLaw (hc k) :=
    WP_U1.pi_eq_sum_smul_pi (n := fun k => (GyL k).Ny) (fun _ => G.heightLaw)
      (fun k b => (GyL k).heightLaw ((GyL k).heightSet b)) (fun k b => (GyL k).heightClassLaw b)
      fun k => by rw [heightLaw_congr (hy k).symm]; exact WP_U1.heightLaw_eq_sum (GyL k)
  unfold WP_U3.stripMeasure cellMeasure
  rw [hP, WP_U1.prod_sum_smul_left, lintegral_finsetSum_measure]
  refine Finset.sum_congr rfl fun gc _ => ?_
  rw [WP_U1.prod_sum_smul_right _ _ _ _ _ hH, lintegral_smul_measure, lintegral_finsetSum_measure,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun hc _ => ?_
  rw [lintegral_smul_measure, smul_eq_mul, ← mul_assoc]
  congr 1
  rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun l _ => WP_U3.pGap_nonneg _ _),
    ENNReal.ofReal_prod_of_nonneg (fun l _ => WP_U3.pGap_nonneg _ _),
    ENNReal.ofReal_prod_of_nonneg (fun k _ => WP_U3.pHeight_nonneg _ _)]
  simp_rw [WP_U3.gapLaw_gapSet_eq, WP_U3.heightLaw_heightSet_eq]

/-- Under the law given the cells, every gap and height lies in its cell. -/
theorem ae_cellMeasure_mem {K : ℕ} (GgL : Fin K → StripGrid) (GyL : Fin (K + 1) → StripGrid)
    (gc : (l : Fin K) → Fin (GgL l).Ng) (hc : (k : Fin (K + 1)) → Fin (GyL k).Ny) :
    ∀ᵐ p ∂(cellMeasure GgL GyL gc hc), (∀ l, p.1 l ∈ (GgL l).gapSet (gc l)) ∧
      ∀ k, p.2 k ∈ (GyL k).heightSet (hc k) := by
  have : ∀ l, IsProbabilityMeasure ((GgL l).gapClassLaw (gc l)) := fun l =>
    WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : ∀ k, IsProbabilityMeasure ((GyL k).heightClassLaw (hc k)) := fun k =>
    WP_U1.isProbabilityMeasure_heightClassLaw _ _
  have hE : ∀ᵐ x ∂(Measure.pi fun l => (GgL l).gapClassLaw (gc l)),
      ∀ l, x l ∈ (GgL l).gapSet (gc l) := by
    rw [ae_all_iff]
    intro l
    exact (measurePreserving_eval (fun l => (GgL l).gapClassLaw (gc l)) l).quasiMeasurePreserving.ae
      (ae_cond_mem (WP_U1.measurableSet_gapSet _ (gc l)))
  have hY : ∀ᵐ y ∂(Measure.pi fun k => (GyL k).heightClassLaw (hc k)),
      ∀ k, y k ∈ (GyL k).heightSet (hc k) := by
    rw [ae_all_iff]
    intro k
    exact (measurePreserving_eval (fun k => (GyL k).heightClassLaw (hc k)) k).quasiMeasurePreserving.ae
      (ae_cond_mem (WP_U3.measurableSet_heightSet _ (hc k)))
  unfold cellMeasure
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hE,
    Measure.quasiMeasurePreserving_snd.ae hY] with p h1 h2
  exact ⟨h1, h2⟩

/-! ## Older cells determine younger cells -/

/-- A point of an older cell `b'` has the younger cell `b` that contains `b'`. -/
theorem hCell_eq_of_subset {G G' : StripGrid} {b : Fin G.Ny} {b' : Fin G'.Ny}
    (hsub : G'.heightSet b' ⊆ G.heightSet b) {y : ℝ} (hy : y ∈ G'.heightSet b') :
    hCell G y = b :=
  WP_U3.classOf_eq (WP_U1.heightSet_disjoint G) (hsub hy)

theorem gCell_eq_of_subset {G G' : StripGrid} {a : Fin G.Ng} {a' : Fin G'.Ng}
    (hsub : G'.gapSet a' ⊆ G.gapSet a) {x : ℝ} (hx : x ∈ G'.gapSet a') : gCell G x = a :=
  WP_U3.classOf_eq (WP_U1.gapSet_disjoint G) (hsub hx)

end Y1

namespace RevGrids

open Y1

variable (R : RevGrids)

/-- (R1) iterated for the heights: a cell of the age index `i` lies in one cell of every younger
age index `i' ≤ i`. -/
theorem refY_le {i' i : Fin (R.w + R.Ly + 1)} (hii : i' ≤ i) (b : Fin (R.Gy i).Ny) :
    ∃ b' : Fin (R.Gy i').Ny, (R.Gy i).heightSet b ⊆ (R.Gy i').heightSet b' := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨i', hi'⟩ := i'
  simp only [Fin.mk_le_mk] at hii
  induction i, hii using Nat.le_induction with
  | base => exact ⟨b, subset_rfl⟩
  | succ i hle ih =>
    obtain ⟨c, hc⟩ := R.refY ⟨i, by omega⟩ b
    obtain ⟨b', hb'⟩ := ih (by omega) c
    exact ⟨b', hc.trans hb'⟩

/-- (R1) iterated for the gaps. -/
theorem refG_le {i' i : Fin (R.w + R.Lg)} (hii : i' ≤ i) (a : Fin (R.Gg i).Ng) :
    ∃ a' : Fin (R.Gg i').Ng, (R.Gg i).gapSet a ⊆ (R.Gg i').gapSet a' := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨i', hi'⟩ := i'
  simp only [Fin.mk_le_mk] at hii
  induction i, hii using Nat.le_induction with
  | base => exact ⟨a, subset_rfl⟩
  | succ i hle ih =>
    obtain ⟨c, hc⟩ := R.refG i hi a
    obtain ⟨a', ha'⟩ := ih (by omega) c
    exact ⟨a', hc.trans ha'⟩

/-- Two heights in one cell of an older age have the same cell at every younger age. -/
theorem hCell_eq_of_mem {i' i : Fin (R.w + R.Ly + 1)} (hii : i' ≤ i) {b : Fin (R.Gy i).Ny}
    {y y' : ℝ} (hy : y ∈ (R.Gy i).heightSet b) (hy' : y' ∈ (R.Gy i).heightSet b) :
    hCell (R.Gy i') y = hCell (R.Gy i') y' := by
  obtain ⟨b', hb'⟩ := R.refY_le hii b
  rw [hCell_eq_of_subset hb' hy, hCell_eq_of_subset hb' hy']

/-- Two gaps in one cell of an older age have the same cell at every younger age. -/
theorem gCell_eq_of_mem {i' i : Fin (R.w + R.Lg)} (hii : i' ≤ i) {a : Fin (R.Gg i).Ng}
    {x x' : ℝ} (hx : x ∈ (R.Gg i).gapSet a) (hx' : x' ∈ (R.Gg i).gapSet a) :
    gCell (R.Gg i') x = gCell (R.Gg i') x' := by
  obtain ⟨a', ha'⟩ := R.refG_le hii a
  rw [gCell_eq_of_subset ha' hx, gCell_eq_of_subset ha' hx']

end RevGrids

end

end TSPConstant3
