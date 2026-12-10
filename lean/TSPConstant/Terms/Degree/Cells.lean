/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Degree.Event

/-!
# The cells of Proposition 8.32: the minorant and its integral

Helper module of `Terms/Degree` (package WP-T7), for the steps "Probability of `E'`" and
"Integration" of the proof of Proposition 8.32 (`prop:Mcells`):

* `cellDisks`: the disk data that `MCell.adm` chooses at `(ξ₁, ξ₂, η)`;
* `gFun`: the minorant `g ξ η D = ∑_C 1_{C.region}(ξ, η, D) P_D(E'_C)` of
  `le_lintegral_farLast3_level`; `gFun_le`: it is at most `degLam` (the regions are pairwise
  disjoint, so at most one cell contributes, and `probE_le_degLam` bounds that one);
* `value_le_integral`: the sum (8.23) is at most `(πκ/2) ∫∫ dξ ∫ dη ∫ 2D⁶ g dD`, because the size
  integral over a bin is `Ψ` (`lintegral_bin_probE`) and `μ_Z ≤ |Z ∩ B(o, 1)|`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T7

variable {κ c : ℝ}

/-! ### Sums over lists -/

theorem list_sum_indicator_le {α ι : Type*} (L : List ι) (R : ι → Set α) (f : ι → α → ℝ≥0∞)
    (hdisj : L.Pairwise fun i j => Disjoint (R i) (R j)) (a : α) (B : ℝ≥0∞)
    (hB : ∀ i ∈ L, a ∈ R i → f i a ≤ B) : (L.map fun i => (R i).indicator (f i) a).sum ≤ B := by
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.map_cons, List.sum_cons]
    by_cases ha : a ∈ R i
    · have hz : (L.map fun j => (R j).indicator (f j) a).sum = 0 := by
        refine List.sum_eq_zero fun y hy => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy
        exact indicator_of_notMem (Set.disjoint_left.mp (hdisj.1 j hj) ha) _
      rw [hz, add_zero, indicator_of_mem ha]
      exact hB i List.mem_cons_self ha
    · rw [indicator_of_notMem ha, zero_add]
      exact ih hdisj.2 fun j hj => hB j (List.mem_cons_of_mem i hj)

theorem list_sum_le_lintegral {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (L : List ι)
    (f : ι → α → ℝ≥0∞) :
    (L.map fun i => ∫⁻ x, f i x ∂μ).sum ≤ ∫⁻ x, (L.map fun i => f i x).sum ∂μ := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

theorem list_sum_le_sum {ι : Type*} (L : List ι) {f g : ι → ℝ≥0∞} (h : ∀ i ∈ L, f i ≤ g i) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem ofReal_list_sum_le_sum {ι : Type*} (L : List ι) (f : ι → ℝ) :
    ENNReal.ofReal (L.map f).sum ≤ (L.map fun i => ENNReal.ofReal (f i)).sum := by
  induction L with
  | nil => simp
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact ENNReal.ofReal_add_le.trans (add_le_add le_rfl ih)

theorem list_mul_sum {ι : Type*} (L : List ι) (a : ℝ≥0∞) (f : ι → ℝ≥0∞) :
    a * (L.map f).sum = (L.map fun i => a * f i).sum := by
  induction L with
  | nil => simp
  | cons i L ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]

/-! ### The chosen disk data and the minorant -/

/-- Disk data for the points outside a cell (never used by the bounds). -/
def defaultDisks : MDisks := ⟨fun _ => (0, 0), fun _ => 0, fun _ => 1, fun _ => 0, fun _ => 0⟩

open Classical in
/-- The disk data that `MCell.adm` chooses at `(ξ₁, ξ₂, η)`. -/
def cellDisks (C : MCell κ c) (ξ : Pt × Pt) (η : ℝ) : MDisks :=
  if h : ξ.1 ∈ csqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1 ∧ ξ.2 ∈ csqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1 ∧
      η ∈ Ioc C.ηlo C.ηhi then Classical.choose (C.adm ξ.1 h.1 ξ.2 h.2.1 η h.2.2)
  else defaultDisks

theorem cellDisks_spec (C : MCell κ c) {ξ : Pt × Pt} {η : ℝ}
    (h : ξ.1 ∈ csqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1 ∧ ξ.2 ∈ csqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1 ∧
      η ∈ Ioc C.ηlo C.ηhi) :
    (∀ Dsz, C.Dlo ≤ Dsz → (∀ D' ∈ C.Dhi, Dsz ≤ D') →
      (cellDisks C ξ η).Admissible κ c ξ.1 ξ.2 η Dsz) ∧
      C.Ψ ≤ (cellDisks C ξ η).Psi C.Dlo C.Dhi := by
  unfold cellDisks
  split_ifs
  exact Classical.choose_spec (C.adm ξ.1 h.1 ξ.2 h.2.1 η h.2.2)

/-- The term of one cell in the minorant: `P_D(E')` on the region of the cell. -/
def cellFun (C : MCell κ c) (ξ : Pt × Pt) (η D : ℝ) : ℝ≥0∞ :=
  C.region.indicator (fun p => ENNReal.ofReal ((cellDisks C p.1 p.2.1).probE p.2.2)) (ξ, η, D)

/-- The minorant `g` of `le_lintegral_farLast3_level` built from the cells. -/
def gFun (cM : MCells κ c) (ξ : Pt × Pt) (η D : ℝ) : ℝ≥0∞ :=
  (cM.cells.map fun C => cellFun C ξ η D).sum

theorem sqr_subset_csqr (x0 y0 h : ℝ) : sqr x0 y0 h ⊆ csqr x0 y0 h :=
  Set.prod_mono Ico_subset_Icc_self Ico_subset_Icc_self

/-- The cell conditions at a point of the region with `ξ` in the open unit disk. -/
theorem cond_of_mem_region (C : MCell κ c) {ξ : Pt × Pt} {η : ℝ}
    (hξ : ξ ∈ sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) (hη : η ∈ Ioc C.ηlo C.ηhi)
    (h1 : euclidDist ξ.1 (0, 0) ≤ 1) (h2 : euclidDist ξ.2 (0, 0) ≤ 1) :
    ξ.1 ∈ csqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1 ∧ ξ.2 ∈ csqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1 ∧
      η ∈ Ioc C.ηlo C.ηhi :=
  ⟨⟨sqr_subset_csqr _ _ _ hξ.1, h1⟩, ⟨sqr_subset_csqr _ _ _ hξ.2, h2⟩, hη⟩

/-- The term of a cell is at most `degLam` at every point of the open unit disks. -/
theorem cellFun_le (hκ : 0 < κ) (C : MCell κ c) {ξ : Pt × Pt} (h1 : euclidDist ξ.1 (0, 0) < 1)
    (h2 : euclidDist ξ.2 (0, 0) < 1) {η : ℝ} (hη : 0 < η) {D : ℝ} (hD : 0 < D) (ω : ℝ)
    (hr : (ξ, η, D) ∈ C.region) :
    ENNReal.ofReal ((cellDisks C ξ η).probE D) ≤ degLam κ c (vPt D ω ξ.1 ξ.2) (2 * κ * D * η) := by
  obtain ⟨hξ, hη', hDb⟩ := hr
  have hc := cond_of_mem_region C hξ hη' h1.le h2.le
  have hadm := (cellDisks_spec C hc).1 D hDb.1.le hDb.2
  exact probE_le_degLam hκ hD hη.le h1 h2 hadm ω

/-- **`g ≤ Φ`** (`hg` of `le_lintegral_farLast3_level`). -/
theorem gFun_le (hκ : 0 < κ) (cM : MCells κ c) (ξ : Pt × Pt) (h1 : euclidDist ξ.1 (0, 0) < 1)
    (h2 : euclidDist ξ.2 (0, 0) < 1) (η : ℝ) (hη : 0 < η) (D : ℝ) (hD : 0 < D) (ω : ℝ) :
    gFun cM ξ η D ≤ degLam κ c ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]
      (2 * κ * D * η) :=
  list_sum_indicator_le cM.cells (fun C => C.region)
    (fun C p => ENNReal.ofReal ((cellDisks C p.1 p.2.1).probE p.2.2)) cM.disj (ξ, η, D) _
    fun C _ hr => cellFun_le hκ C h1 h2 hη hD ω hr

/-! ### The integral of the minorant -/

/-- The size integral of one cell (the step "Integration" of the proof of Proposition 8.32). -/
theorem le_lintegral_cellFun (C : MCell κ c) {ξ : Pt × Pt}
    (hS : ξ ∈ cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1) (η : ℝ) :
    ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
        (fun _ => ENNReal.ofReal C.Ψ) (ξ, η) ≤
      ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (2 * D ^ 6) * cellFun C ξ η D := by
  by_cases hm : (ξ, η) ∈ (sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi
  · rw [indicator_of_mem hm]
    obtain ⟨hξ, hη⟩ := hm
    have hc := cond_of_mem_region C hξ hη hS.1 hS.2
    obtain ⟨hadm, hΨ⟩ := cellDisks_spec C hc
    set Dm := cellDisks C ξ η with hDm
    set bin := {D : ℝ | C.Dlo < D ∧ ∀ D' ∈ C.Dhi, D ≤ D'} with hbin
    obtain ⟨hr, hk, hk2⟩ := (hadm C.Dlo le_rfl fun D' hD' => (C.D_pos.2 D' hD').le).limits
    have hfun : ∀ D, ENNReal.ofReal (2 * D ^ 6) * cellFun C ξ η D =
        bin.indicator (fun D => ENNReal.ofReal (2 * D ^ 6) * ENNReal.ofReal (Dm.probE D)) D := by
      intro D
      by_cases hD : D ∈ bin
      · rw [indicator_of_mem hD, cellFun, indicator_of_mem
          (show (ξ, η, D) ∈ C.region from ⟨hξ, hη, hD⟩)]
      · rw [indicator_of_notMem hD, cellFun, indicator_of_notMem
          (fun (h : (ξ, η, D) ∈ C.region) => hD h.2.2), mul_zero]
    have hsub : bin ⊆ Ioi (0 : ℝ) := fun D hD => C.D_pos.1.trans hD.1
    simp_rw [hfun]
    rw [lintegral_indicator (measurableSet_setOf_bin C.Dlo C.Dhi),
      Measure.restrict_restrict (measurableSet_setOf_bin C.Dlo C.Dhi),
      inter_eq_left.mpr hsub, lintegral_bin_probE Dm C.D_pos.1.le C.Dhi
        (fun D hD => (C.D_pos.2 D hD).le) hr hk hk2]
    exact ENNReal.ofReal_le_ofReal hΨ
  · rw [indicator_of_notMem hm]
    exact bot_le

theorem measurableSet_sqr (x0 y0 h : ℝ) : MeasurableSet (sqr x0 y0 h) :=
  measurableSet_Ico.prod measurableSet_Ico

/-- The integral of the indicator of one cell over `ξ` and `η`. -/
theorem lintegral_cell_indicator (C : MCell κ c) :
    ENNReal.ofReal (C.μ1 * C.μ2 * (C.ηhi - C.ηlo) * C.Ψ) ≤
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ),
        ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
          (fun _ => ENNReal.ofReal C.Ψ) (ξ, η) := by
  set Q := sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h with hQ
  have hQm : MeasurableSet Q := (measurableSet_sqr _ _ _).prod (measurableSet_sqr _ _ _)
  have hinner : ∀ ξ, ∫⁻ η in Ioi (0 : ℝ), (Q ×ˢ Ioc C.ηlo C.ηhi).indicator
      (fun _ => ENNReal.ofReal C.Ψ) (ξ, η) =
      Q.indicator (fun _ => ENNReal.ofReal C.Ψ * ENNReal.ofReal (C.ηhi - C.ηlo)) ξ := by
    intro ξ
    by_cases hξ : ξ ∈ Q
    · rw [indicator_of_mem hξ]
      have hf : (fun η => (Q ×ˢ Ioc C.ηlo C.ηhi).indicator
          (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)) =
          (Ioc C.ηlo C.ηhi).indicator (fun _ => ENNReal.ofReal C.Ψ) := by
        funext η
        by_cases hη : η ∈ Ioc C.ηlo C.ηhi
        · rw [indicator_of_mem hη, indicator_of_mem (show (ξ, η) ∈ Q ×ˢ Ioc C.ηlo C.ηhi
            from ⟨hξ, hη⟩)]
        · rw [indicator_of_notMem hη,
            indicator_of_notMem (fun (h : (ξ, η) ∈ Q ×ˢ Ioc C.ηlo C.ηhi) => hη h.2)]
      rw [hf, lintegral_indicator_const measurableSet_Ioc,
        Measure.restrict_apply measurableSet_Ioc,
        inter_eq_left.mpr (fun η (hη : η ∈ Ioc C.ηlo C.ηhi) => lt_of_le_of_lt C.η_le.1 hη.1),
        Real.volume_Ioc]
    · rw [indicator_of_notMem hξ]
      have hf : (fun η => (Q ×ˢ Ioc C.ηlo C.ηhi).indicator
          (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)) = fun _ => 0 := by
        funext η
        exact indicator_of_notMem (fun (h : (ξ, η) ∈ Q ×ˢ Ioc C.ηlo C.ηhi) => hξ h.1) _
      rw [hf, lintegral_zero]
  simp_rw [hinner]
  rw [lintegral_indicator_const hQm, Measure.restrict_apply hQm, hQ, prod_inter_prod,
    Measure.volume_eq_prod, Measure.prod_prod]
  have hμ1 : ENNReal.ofReal C.μ1 ≤ volume (sqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1) :=
    ENNReal.ofReal_le_of_le_toReal C.μ1_le.2
  have hμ2 : ENNReal.ofReal C.μ2 ≤ volume (sqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1) :=
    ENNReal.ofReal_le_of_le_toReal C.μ2_le.2
  have hΔ : 0 ≤ C.ηhi - C.ηlo := by linarith [C.η_le.2]
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg C.μ1_le.1 C.μ2_le.1) hΔ),
    ENNReal.ofReal_mul (mul_nonneg C.μ1_le.1 C.μ2_le.1), ENNReal.ofReal_mul C.μ1_le.1]
  calc ENNReal.ofReal C.μ1 * ENNReal.ofReal C.μ2 * ENNReal.ofReal (C.ηhi - C.ηlo) *
        ENNReal.ofReal C.Ψ
      ≤ volume (sqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1) * volume (sqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1) *
          ENNReal.ofReal (C.ηhi - C.ηlo) * ENNReal.ofReal C.Ψ := by gcongr
    _ = _ := by ring

/-- **The sum (8.23) is at most the integral of the minorant.** -/
theorem value_le_integral (hκ : 0 < κ) (cM : MCells κ c) :
    ENNReal.ofReal cM.value ≤ ENNReal.ofReal (Real.pi * κ / 2) *
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * D ^ 6) * gFun cM ξ η D := by
  have hS : MeasurableSet (cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1 : Set (Pt × Pt)) :=
    (WP_N3a.measurableSet_cdisk _ _).prod (WP_N3a.measurableSet_cdisk _ _)
  unfold MCells.value
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  set L := cM.cells
  set G : Pt × Pt → ℝ → ℝ≥0∞ := fun ξ η => (L.map fun C =>
    ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
      (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)).sum with hG
  have hpt : ∀ ξ ∈ cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∀ η : ℝ, G ξ η ≤
      ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (2 * D ^ 6) * gFun cM ξ η D := by
    intro ξ hξ η
    unfold gFun
    simp_rw [list_mul_sum]
    exact (list_sum_le_sum L fun C _ => le_lintegral_cellFun C hξ η).trans
      (list_sum_le_lintegral _ L _)
  calc ENNReal.ofReal (L.map fun D => D.μ1 * D.μ2 * (D.ηhi - D.ηlo) * D.Ψ).sum
      ≤ (L.map fun C => ENNReal.ofReal (C.μ1 * C.μ2 * (C.ηhi - C.ηlo) * C.Ψ)).sum :=
        ofReal_list_sum_le_sum L _
    _ ≤ (L.map fun C => ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ),
          ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
            (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)).sum :=
        list_sum_le_sum L fun C _ => lintegral_cell_indicator C
    _ ≤ ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, (L.map fun C => ∫⁻ η in Ioi (0 : ℝ),
          ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
            (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)).sum := list_sum_le_lintegral _ L _
    _ ≤ ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ), G ξ η :=
        lintegral_mono fun ξ => list_sum_le_lintegral _ L _
    _ ≤ _ := setLIntegral_mono' hS fun ξ hξ => lintegral_mono fun η => hpt ξ hξ η

end WP_T7

end

end TSPConstant
