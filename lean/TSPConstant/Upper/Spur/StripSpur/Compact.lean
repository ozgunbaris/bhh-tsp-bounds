/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Split0

/-!
# The points of a neighbour strip in the windows of the pieces

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Lemma 9.12 `ub:lem:pieces`, used in the
proof of Proposition 9.16). For fixed disjoint windows `(a_v, a_v + c_v]` of a strip, the
vertices of an independent infinite renewal strip in the windows, each moved by `-a_v`, are
independent Poisson families: in the window `v` a Poisson number of mean `h c_v` of independent
points with the law `winLaw G c_v` (uniform on `(0, c_v]` times the law of a height). The law
of these families does not depend on the positions `a_v` (the decoupling of Step 2 of the
proof of Proposition 9.16).

* `winLaw`, `decSum`: the law of the points of one window and the mean over the families of
  all windows.
* `map_cond_window`: the conditional law of a window cell of WP-U6a's split, moved to the
  origin, is `winLaw`.
* `lintegral_iStrip_decouple`: a function of the set of vertices of the strip in the windows
  integrates against the infinite strip as against the families of the windows.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

noncomputable section

open BHHBounds (Pt)
open BHHBounds.Upper (hist poissonProb)

/-- The law of a point of a window of length `c` moved to the origin: uniform on `(0, c]` times
the law of a height (the zero measure for `c = 0`). -/
def winLaw (G : StripGrid) (c : ℝ) : Measure (ℝ × ℝ) :=
  ((volume : Measure ℝ)[|Ioc 0 c]).prod G.heightLaw

instance isFiniteMeasure_winLaw (G : StripGrid) (c : ℝ) : IsFiniteMeasure (winLaw G c) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  unfold winLaw
  infer_instance

/-- The mean of `F` over independent Poisson families of points in `K` windows of lengths `c v`
(Lemma 9.12): `j v` points in the window `v`, with probability `poissonProb (h c_v) (j v)`, each
with the law `winLaw G (c v)`. -/
def decSum (G : StripGrid) {K : ℕ} (c : Fin K → ℝ)
    (F : (j : Fin K → ℕ) → ((v : Fin K) → Fin (j v) → Pt) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' j : Fin K → ℕ, ENNReal.ofReal (∏ v, poissonProb (G.h * c v) (j v)) *
    ∫⁻ y, F j y ∂(Measure.pi fun v => Measure.pi fun _ : Fin (j v) => winLaw G (c v))

/-- The image of the Lebesgue measure under `x ↦ T x - a`. -/
theorem map_volume_affine {T : ℝ} (hT : 0 < T) (a : ℝ) :
    Measure.map (fun x : ℝ => T * x - a) volume = ENNReal.ofReal T⁻¹ • volume := by
  have h1 : (fun x : ℝ => T * x - a) = (fun x => x + -a) ∘ (fun x => T * x) := by
    funext x
    simp [sub_eq_add_neg]
  rw [h1, ← Measure.map_map (measurable_add_const _) (measurable_const_mul _),
    Real.map_volume_mul_left hT.ne', Measure.map_smul, map_add_right_eq_self,
    abs_of_pos (inv_pos.mpr hT)]
  exact (measurable_add_const _).aemeasurable

/-- The conditional law of the window cell `(a/T, (a + c)/T] × ℝ` of the split of the rescaled
window `(0, 1]`, moved by `x ↦ T x - a`, is the law `winLaw G c` (Lemma 9.12: given that a
vertex lies in a window, its position is uniform on the window and its height keeps its law). -/
theorem map_cond_window (G : StripGrid) {T a c : ℝ} (hT : 0 < T) (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hac : a + c ≤ T) :
    Measure.map (fun z : ℝ × ℝ => (T * z.1 - a, z.2))
        ((((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw)[|
          Ioc (a / T) ((a + c) / T) ×ˢ (univ : Set ℝ)]) = winLaw G c := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  rw [WP_U6a.cond_prod_univ, WP_U6a.cond_unit_Ioc (by positivity)
    (by rw [div_le_one hT]; exact hac)]
  have hf : Measurable fun x : ℝ => T * x - a := by fun_prop
  have heq : (fun z : ℝ × ℝ => (T * z.1 - a, z.2)) = Prod.map (fun x => T * x - a) id := rfl
  rw [heq, ← Measure.map_prod_map _ _ hf measurable_id, Measure.map_id]
  unfold winLaw
  congr 1
  rw [Measure.map_smul]
  on_goal 2 => exact hf.aemeasurable
  have hpre : Ioc (a / T) ((a + c) / T) = (fun x => T * x - a) ⁻¹' Ioc 0 c := by
    ext x
    simp only [Set.mem_Ioc, Set.mem_preimage]
    rw [div_lt_iff₀ hT, le_div_iff₀ hT]
    constructor
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      constructor <;> linarith
  rw [hpre, ← Measure.restrict_map hf measurableSet_Ioc, map_volume_affine hT,
    Measure.restrict_smul, smul_smul, ProbabilityTheory.cond, Real.volume_Ioc, sub_zero]
  congr 1
  have hcT : (a + c) / T - a / T = c * T⁻¹ := by
    field_simp
    ring
  rw [hcT, ENNReal.ofReal_mul hc]
  have hT1 : ENNReal.ofReal T⁻¹ ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    exact inv_pos.mpr hT
  have hT2 : ENNReal.ofReal T⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ENNReal.mul_inv (Or.inr hT2) (Or.inr hT1), mul_assoc, ENNReal.inv_mul_cancel hT1 hT2,
    mul_one]

/-- Under a product of products of conditional laws, almost every point lies in the set of its
conditional law. -/
theorem ae_pi_pi_cond_mem {α ι : Type*} [MeasurableSpace α] [Fintype ι] (ν : Measure α)
    [IsFiniteMeasure ν] (U : ι → Set α) (hU : ∀ c, MeasurableSet (U c)) (j : ι → ℕ) :
    ∀ᵐ y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]),
      ∀ c l, y c l ∈ U c := by
  refine ae_all_iff.mpr fun c => ae_all_iff.mpr fun l => ?_
  rw [ae_iff]
  have h1 : (ν[|U c]) (U c)ᶜ = 0 := by
    rw [ProbabilityTheory.cond_apply (hU c), Set.inter_compl_self, measure_empty, mul_zero]
  have h2 : (Measure.pi fun _ : Fin (j c) => ν[|U c]) {x | ¬x l ∈ U c} = 0 :=
    Measure.pi_eval_preimage_null (fun _ : Fin (j c) => ν[|U c]) h1
  exact Measure.pi_eval_preimage_null (fun c => Measure.pi fun _ : Fin (j c) => ν[|U c]) h2

/-! ## The cells of the split for the windows -/

section Cells

variable {K : ℕ} (a cl : Fin K → ℝ) (T : ℝ)

/-- The window `v` rescaled to `(0, 1]`, as a vertical cell. -/
def winCell (v : Fin K) : Set (ℝ × ℝ) := Ioc (a v / T) ((a v + cl v) / T) ×ˢ (univ : Set ℝ)

/-- The cells of the split: the `K` rescaled windows and, last, the rest of the plane. -/
def cellU (c : Fin (K + 1)) : Set (ℝ × ℝ) :=
  if h : c.val < K then winCell a cl T ⟨c.val, h⟩ else (⋃ v, winCell a cl T v)ᶜ

/-- The windows in the coordinates of the strip. -/
def absW : Set Pt := ⋃ v, Ioc (a v) (a v + cl v) ×ˢ (univ : Set ℝ)

/-- The rescaling of the first coordinate by `T`. -/
def scaleT (z : ℝ × ℝ) : ℝ × ℝ := (T * z.1, z.2)

theorem measurable_scaleT : Measurable (scaleT T) := by
  unfold scaleT
  fun_prop

theorem measurableSet_winCell (v : Fin K) : MeasurableSet (winCell a cl T v) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem measurableSet_cellU (c : Fin (K + 1)) : MeasurableSet (cellU a cl T c) := by
  unfold cellU
  split_ifs
  · exact measurableSet_winCell a cl T _
  · exact (MeasurableSet.iUnion (measurableSet_winCell a cl T)).compl

theorem cellU_succAbove (v : Fin K) :
    cellU a cl T ((Fin.last K).succAbove v) = winCell a cl T v := by
  rw [Fin.succAbove_last_apply]
  unfold cellU
  rw [dite_eq_left (by simp)]
  rfl

theorem cellU_last : cellU a cl T (Fin.last K) = (⋃ v, winCell a cl T v)ᶜ := by
  unfold cellU
  rw [dite_eq_right (by simp)]

variable {a cl T}

theorem disjoint_winCell (hT : 0 < T) (hdis : ∀ v v' : Fin K, v < v' → a v + cl v ≤ a v')
    {v v' : Fin K} (hvv : v < v') : Disjoint (winCell a cl T v) (winCell a cl T v') := by
  refine Set.disjoint_left.mpr fun z h h' => ?_
  have h1 := h.1.2
  have h2 := h'.1.1
  have h3 : (a v + cl v) / T ≤ a v' / T := div_le_div_of_nonneg_right (hdis v v' hvv) hT.le
  linarith

theorem pairwise_disjoint_cellU (hT : 0 < T) (hdis : ∀ v v' : Fin K, v < v' → a v + cl v ≤ a v') :
    Pairwise (Function.onFun Disjoint (cellU a cl T)) := by
  intro c c' hcc
  simp only [Function.onFun, cellU]
  split_ifs with h1 h2 h2
  · have hne : (⟨c.val, h1⟩ : Fin K) ≠ ⟨c'.val, h2⟩ := fun h => hcc (Fin.ext (by
      simpa using congrArg Fin.val h))
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_winCell hT hdis h
    · exact (disjoint_winCell hT hdis h).symm
  · exact Set.disjoint_compl_right_iff_subset.mpr (Set.subset_iUnion (winCell a cl T) _)
  · exact Set.disjoint_compl_left_iff_subset.mpr (Set.subset_iUnion (winCell a cl T) _)
  · exact absurd (Fin.ext (by omega)) hcc

theorem iUnion_cellU : ⋃ c, cellU a cl T c = univ := by
  refine Set.eq_univ_of_forall fun z => ?_
  by_cases hz : z ∈ ⋃ v, winCell a cl T v
  · obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hz
    refine Set.mem_iUnion.mpr ⟨(Fin.last K).succAbove v, ?_⟩
    rw [cellU_succAbove]
    exact hv
  · refine Set.mem_iUnion.mpr ⟨Fin.last K, ?_⟩
    rw [cellU_last]
    exact hz

theorem scaleT_mem_absW (hT : 0 < T) {v : Fin K} {z : ℝ × ℝ} (hz : z ∈ winCell a cl T v) :
    scaleT T z ∈ absW a cl := by
  refine Set.mem_iUnion.mpr ⟨v, ?_⟩
  obtain ⟨⟨h1, h2⟩, -⟩ := hz
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · have := (div_lt_iff₀ hT).mp h1
    simp only [scaleT]
    linarith
  · have := (le_div_iff₀ hT).mp h2
    simp only [scaleT]
    linarith

theorem scaleT_not_mem_absW (hT : 0 < T) {z : ℝ × ℝ} (hz : z ∈ (⋃ v, winCell a cl T v)ᶜ) :
    scaleT T z ∉ absW a cl := by
  intro hgz
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hgz
  refine hz (Set.mem_iUnion.mpr ⟨v, ?_⟩)
  obtain ⟨⟨h1, h2⟩, -⟩ := hv
  simp only [scaleT] at h1 h2
  refine ⟨⟨?_, ?_⟩, Set.mem_univ _⟩
  · rw [div_lt_iff₀ hT]
    linarith
  · rw [le_div_iff₀ hT]
    linarith

/-- The mass of a rescaled window under `Unif(0, 1] ⊗ heightLaw`, times `h T`. -/
theorem mass_winCell (G : StripGrid) (hT : 0 < T) (ha : ∀ v, 0 ≤ a v) (hcl : ∀ v, 0 ≤ cl v)
    (haT : ∀ v, a v + cl v ≤ T) (v : Fin K) :
    G.h * T * ((((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw)
      (winCell a cl T v)).toReal = G.h * cl v := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  unfold winCell
  rw [WP_U6a.prod_univ_apply, Measure.restrict_apply measurableSet_Ioc]
  have hsub : Ioc (a v / T) ((a v + cl v) / T) ⊆ Ioc 0 1 := by
    refine Set.Ioc_subset_Ioc (by have := ha v; positivity) ?_
    rw [div_le_one hT]
    exact haT v
  have hnn : 0 ≤ (a v + cl v) / T - a v / T := by
    have := hcl v
    rw [sub_nonneg]
    exact div_le_div_of_nonneg_right (by linarith) hT.le
  rw [Set.inter_eq_left.mpr hsub, Real.volume_Ioc, ENNReal.toReal_ofReal hnn]
  field_simp
  ring

end Cells

/-- The weights of the counts of a cell, times the total masses, sum to `1`. -/
theorem tsum_poissonProb_mul_cond {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] (U : Set α) {lam : ℝ} (hlam : 0 ≤ lam) (hlam0 : ν U = 0 → lam = 0) :
    ∑' k, ENNReal.ofReal (poissonProb lam k) * (ν[|U]) univ ^ k = 1 := by
  by_cases h0 : ν U = 0
  · have hc0 : ν[|U] = 0 := by
      rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.mpr h0, smul_zero]
    rw [tsum_eq_single 0]
    · simp [hlam0 h0, poissonProb]
    · intro k hk
      simp [hc0, hk]
  · have : IsProbabilityMeasure (ν[|U]) := cond_isProbabilityMeasure h0
    simp only [measure_univ, one_pow, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => BHHBounds.Upper.poissonProb_nonneg hlam k)
      (BHHBounds.Upper.hasSum_poissonProb _).summable,
      (BHHBounds.Upper.hasSum_poissonProb _).tsum_eq, ENNReal.ofReal_one]

/-- The function of the vertices of the cells, before the last cell is dropped. -/
def cellFun (T : ℝ) (Ψ : Set Pt → ℝ≥0∞) {M : ℕ} (j : Fin M → ℕ)
    (y : (c : Fin M) → Fin (j c) → ℝ × ℝ) : ℝ≥0∞ :=
  Ψ (Set.range fun σ : (Σ c, Fin (j c)) => scaleT T (y σ.1 σ.2))

theorem measurable_cellFun (T : ℝ) (Ψ : Set Pt → ℝ≥0∞)
    (hΨm : ∀ (ι : Type) [Fintype ι], Measurable fun P : ι → Pt => Ψ (Set.range P)) {M : ℕ}
    (j : Fin M → ℕ) : Measurable (cellFun T Ψ j) := by
  have h := hΨm (Σ c, Fin (j c))
  exact h.comp (measurable_pi_iff.mpr fun σ =>
    (measurable_scaleT T).comp ((measurable_pi_apply σ.2).comp (measurable_pi_apply σ.1)))

/-- Step 1 of the decoupling: WP-U6a's split for the cells `cellU`. -/
theorem decouple_split (G : StripGrid) {K : ℕ} {T : ℝ} (hT : 0 < T) (a cl : Fin K → ℝ)
    (hdis : ∀ v v' : Fin K, v < v' → a v + cl v ≤ a v')
    (Ψ : Set Pt → ℝ≥0∞)
    (hΨm : ∀ (ι : Type) [Fintype ι], Measurable fun P : ι → Pt => Ψ (Set.range P))
    (Φ : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞)
    (hΦ : ∀ k, ∀ᵐ r ∂(WP_U6a.iStrip G), r ∈ WP_U6a.iWinEvent T k →
      Φ r = Ψ (Set.range fun i : Fin k => WP_U6a.iPoint r (i.val + 1))) :
    ∫⁻ r, Φ r ∂(WP_U6a.iStrip G) =
      ∑' j : Fin (K + 1) → ℕ,
        ENNReal.ofReal (∏ c, poissonProb (G.h * T *
          ((((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw)
            (cellU a cl T c)).toReal) (j c)) *
          ∫⁻ y, cellFun T Ψ j y ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) =>
            (((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw)[|cellU a cl T c]) := by
  classical
  obtain ⟨f, hfdef⟩ : ∃ f : (r : ℕ) → (Fin r → ℝ × ℝ) → ℝ≥0∞,
      f = fun r x => Ψ (Set.range fun i => scaleT T (x i)) := ⟨_, rfl⟩
  have hfm : ∀ r, Measurable (f r) := by
    intro r
    rw [hfdef]
    exact (hΨm (Fin r)).comp
      (measurable_pi_iff.mpr fun i => (measurable_scaleT T).comp (measurable_pi_apply i))
  have hfs : ∀ r, ∀ σ : Equiv.Perm (Fin r), ∀ x, f r (x ∘ σ) = f r x := by
    intro r σ x
    rw [hfdef]
    simp only [Function.comp_apply]
    congr 1
    exact σ.surjective.range_comp (fun i => scaleT T (x i))
  have hhist : ∀ (r : ℕ) (a' : Fin r → Fin (K + 1)) (c : Fin (K + 1)),
      Fintype.card {i // a' i = c} = hist a' c := by
    intro r a' c
    rw [Fintype.card_subtype]
    unfold hist
    congr
  obtain ⟨e, -⟩ : ∃ e : ∀ (r : ℕ) (a' : Fin r → Fin (K + 1)) (c : Fin (K + 1)),
      {i // a' i = c} ≃ Fin (hist a' c),
      e = fun r a' c => Fintype.equivFinOfCardEq (hhist r a' c) := ⟨_, rfl⟩
  have hf : ∀ r a' x, (∀ i, x i ∈ cellU a cl T (a' i)) →
      f r x = cellFun T Ψ (hist a') (fun c l => x ((e r a' c).symm l).1) := by
    intro r a' x _
    rw [hfdef]
    dsimp only
    unfold cellFun
    congr 1
    ext z
    simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨⟨a' i, e r a' (a' i) ⟨i, rfl⟩⟩, ?_⟩
      simp
    · rintro ⟨σ, rfl⟩
      exact ⟨_, rfl⟩
  have hΦ' : ∀ k, ∀ᵐ r ∂(WP_U6a.iStrip G), r ∈ WP_U6a.iWinEvent T k →
      Φ r = f k (WP_U6a.winPairs T k r) := by
    intro k
    filter_upwards [hΦ k] with r hr hk
    rw [hr hk, hfdef]
    dsimp only
    congr 1
    ext z
    simp only [Set.mem_range, WP_U6a.winPairs, scaleT]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [mul_div_cancel₀ _ hT.ne']
    · rintro ⟨i, rfl⟩
      refine ⟨i, ?_⟩
      rw [mul_div_cancel₀ _ hT.ne']
  exact lintegral_iStrip_split0 G hT (cellU a cl T) (measurableSet_cellU a cl T)
    (pairwise_disjoint_cellU hT hdis) iUnion_cellU Φ f hfm hfs hΦ' (cellFun T Ψ)
    (measurable_cellFun T Ψ hΨm) e hf

/-- Step 2 of the decoupling: the points of the last cell lie outside the windows and do not
matter. -/
theorem cellFun_eq_of_mem {K : ℕ} {T : ℝ} (hT : 0 < T) (a cl : Fin K → ℝ) (Ψ : Set Pt → ℝ≥0∞)
    (hΨW : ∀ A, Ψ A = Ψ (A ∩ absW a cl)) (j : Fin (K + 1) → ℕ)
    (y : (c : Fin (K + 1)) → Fin (j c) → ℝ × ℝ) (hy : ∀ c l, y c l ∈ cellU a cl T c) :
    cellFun T Ψ j y =
      cellFun T Ψ (fun v => j ((Fin.last K).succAbove v))
        (fun v => y ((Fin.last K).succAbove v)) := by
  unfold cellFun
  rw [hΨW, hΨW (Set.range fun σ : (Σ v, Fin (j ((Fin.last K).succAbove v))) =>
    scaleT T (y ((Fin.last K).succAbove σ.1) σ.2))]
  congr 1
  ext z
  simp only [Set.mem_inter_iff, Set.mem_range]
  constructor
  · rintro ⟨⟨⟨c, l⟩, rfl⟩, hz⟩
    refine ⟨?_, hz⟩
    by_cases hc : c.val < K
    · obtain ⟨v, rfl⟩ : ∃ v : Fin K, c = (Fin.last K).succAbove v :=
        ⟨⟨c.val, hc⟩, by rw [Fin.succAbove_last_apply]; exact Fin.ext rfl⟩
      exact ⟨⟨v, l⟩, rfl⟩
    · have hcl : c = Fin.last K := Fin.ext (by have := c.isLt; simp only [Fin.val_last]; omega)
      subst hcl
      have hyl := hy (Fin.last K) l
      rw [cellU_last] at hyl
      exact absurd hz (scaleT_not_mem_absW hT hyl)
  · rintro ⟨⟨σ, rfl⟩, hz⟩
    exact ⟨⟨⟨_, σ.2⟩, rfl⟩, hz⟩

/-- **The decoupling of a neighbour strip** (Lemma 9.12 for the windows of the pieces): let
`(a_v, a_v + c_v]` be disjoint windows in `(0, T]`, and let `Ψ` be a function of a set of points
that depends only on the points in the windows. If a function `Φ` of the infinite strip is, on
the event of `k` vertices in `(0, T]`, the value of `Ψ` at the set of these vertices, then its
mean is the mean of `Ψ` at the points of independent Poisson families in the windows, each
family drawn at the origin with the law `winLaw` and moved by `a_v`. -/
theorem lintegral_iStrip_decouple (G : StripGrid) {K : ℕ} {T : ℝ} (hT : 0 < T)
    (a cl : Fin K → ℝ) (ha : ∀ v, 0 ≤ a v) (hcl : ∀ v, 0 ≤ cl v)
    (hdis : ∀ v v' : Fin K, v < v' → a v + cl v ≤ a v') (haT : ∀ v, a v + cl v ≤ T)
    (Ψ : Set Pt → ℝ≥0∞) (hΨW : ∀ A, Ψ A = Ψ (A ∩ absW a cl))
    (hΨm : ∀ (ι : Type) [Fintype ι], Measurable fun P : ι → Pt => Ψ (Set.range P))
    (Φ : (ℕ → ℝ) × (ℕ → ℝ) → ℝ≥0∞)
    (hΦ : ∀ k, ∀ᵐ r ∂(WP_U6a.iStrip G), r ∈ WP_U6a.iWinEvent T k →
      Φ r = Ψ (Set.range fun i : Fin k => WP_U6a.iPoint r (i.val + 1))) :
    ∫⁻ r, Φ r ∂(WP_U6a.iStrip G) = decSum G cl (fun j y =>
      Ψ (Set.range fun σ : (Σ v, Fin (j v)) => (a σ.1 + (y σ.1 σ.2).1, (y σ.1 σ.2).2))) := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have hP1 : IsProbabilityMeasure ((volume : Measure ℝ).restrict (Ioc 0 1)) :=
    ⟨by simp [Real.volume_Ioc]⟩
  obtain ⟨ν, hνdef⟩ : ∃ ν : Measure (ℝ × ℝ),
      ν = ((volume : Measure ℝ).restrict (Ioc 0 1)).prod G.heightLaw := ⟨_, rfl⟩
  have hνfin : IsFiniteMeasure ν := by
    rw [hνdef]
    infer_instance
  rw [decouple_split G hT a cl hdis Ψ hΨm Φ hΦ, ← hνdef]
  have hlam0 : ∀ c, 0 ≤ G.h * T * (ν (cellU a cl T c)).toReal := fun c => by
    have := G.h_pos
    positivity
  obtain ⟨wt, hwt⟩ : ∃ wt : Fin (K + 1) → ℕ → ℝ≥0∞,
      wt = fun c k => ENNReal.ofReal (poissonProb (G.h * T * (ν (cellU a cl T c)).toReal) k) :=
    ⟨_, rfl⟩
  have hterm : ∀ j : Fin (K + 1) → ℕ,
      ENNReal.ofReal (∏ c, poissonProb (G.h * T * (ν (cellU a cl T c)).toReal) (j c)) *
        ∫⁻ y, cellFun T Ψ j y
          ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|cellU a cl T c]) =
      (∏ c, wt c (j c)) * ∫⁻ y, cellFun T Ψ (fun v => j ((Fin.last K).succAbove v))
        (fun v => y ((Fin.last K).succAbove v))
          ∂(Measure.pi fun c => Measure.pi fun _ : Fin (j c) => ν[|cellU a cl T c]) := by
    intro j
    rw [ENNReal.ofReal_prod_of_nonneg (fun c _ =>
      BHHBounds.Upper.poissonProb_nonneg (hlam0 c) _), hwt]
    refine congrArg₂ (· * ·) rfl ?_
    refine lintegral_congr_ae ?_
    filter_upwards [ae_pi_pi_cond_mem ν (cellU a cl T) (measurableSet_cellU a cl T) j]
      with y hy using cellFun_eq_of_mem hT a cl Ψ hΨW j y hy
  have hlast : ∑' k, wt (Fin.last K) k * (ν[|cellU a cl T (Fin.last K)]) univ ^ k = 1 := by
    rw [hwt]
    refine tsum_poissonProb_mul_cond ν _ (hlam0 _) fun h0 => ?_
    rw [h0, ENNReal.toReal_zero, mul_zero]
  rw [tsum_congr hterm, tsum_lintegral_drop_last wt (fun c => ν[|cellU a cl T c]) hlast
    (cellFun T Ψ) (measurable_cellFun T Ψ hΨm)]
  unfold decSum
  refine tsum_congr fun j => ?_
  rw [ENNReal.ofReal_prod_of_nonneg (fun v _ =>
    BHHBounds.Upper.poissonProb_nonneg (by have := G.h_pos; have := hcl v; positivity) _)]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun v _ => ?_
    rw [hwt]
    dsimp only
    rw [cellU_succAbove, hνdef, mass_winCell G hT ha hcl haT v]
  · simp only [cellU_succAbove]
    have hτ : ∀ v, MeasurePreserving (fun z : ℝ × ℝ => (T * z.1 - a v, z.2))
        (ν[|winCell a cl T v]) (winLaw G (cl v)) := fun v => by
      refine ⟨by fun_prop, ?_⟩
      rw [hνdef]
      exact map_cond_window G hT (ha v) (hcl v) (haT v)
    have hτ2 := measurePreserving_pi _ _ (fun v => measurePreserving_pi _ _
      (fun (_ : Fin (j v)) => hτ v))
    have hGm : Measurable fun y : (v : Fin K) → Fin (j v) → ℝ × ℝ =>
        Ψ (Set.range fun σ : (Σ v, Fin (j v)) => (a σ.1 + (y σ.1 σ.2).1, (y σ.1 σ.2).2)) := by
      refine (hΨm (Σ v, Fin (j v))).comp (measurable_pi_iff.mpr fun σ => ?_)
      have h1 : Measurable fun y : (v : Fin K) → Fin (j v) → ℝ × ℝ => y σ.1 σ.2 :=
        (measurable_pi_apply σ.2).comp (measurable_pi_apply σ.1)
      exact (measurable_const.add h1.fst).prodMk h1.snd
    rw [← hτ2.lintegral_comp hGm]
    refine lintegral_congr fun y => ?_
    unfold cellFun
    congr 1
    ext z
    simp only [Set.mem_range, scaleT]
    constructor
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, by simp⟩
    · rintro ⟨σ, rfl⟩
      exact ⟨σ, by simp⟩

end

end TSPConstant.WP_U6c
