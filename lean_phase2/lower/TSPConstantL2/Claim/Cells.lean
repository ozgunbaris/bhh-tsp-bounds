/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Claim.Prob

/-!
# The cells of Proposition 5.12: the minorant and its integral (steps 7 and 8)

The cell form of the phase-1 degree term (`TSPConstant/Terms/Degree/Cells.lean`), with a list of
boxes at each point of a cell:

* `cellBoxes`: the boxes that `ClaimCell.adm` chooses at `(ξ₁, ξ₂, η)`;
* `gFun`: the minorant `g ξ η D = 1{Distinct6} ∑_C 1_{C.region}(ξ, η, D) ∑_b P_D(E'_b)` of
  `le_lintegral_farLast3_level`; `gFun_le`: it is at most `claimLam` (the regions are pairwise
  disjoint, and `sum_probE_le_claimLam` bounds the cell that contains the point);
* `value_le_integral`: the sum (5.7) is at most `(πκ/2) ∫∫ dξ ∫ dη ∫ 2D⁶ g dD`, because the size
  integral of a box over a bin is its `Ψ` (`lintegral_bin_probE`), `Ψ ≤ ∑_b Ψ_b`, and the shapes
  outside `Distinct6` form a null set (`ae_distinct6_shape`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace ClaimS4

open WP_T7 (vPt)

variable {κ c : ℝ}

open Classical in
/-- The boxes that `ClaimCell.adm` chooses at `(ξ₁, ξ₂, η)`. -/
def cellBoxes (C : ClaimCell κ c) (ξ : Pt × Pt) (η : ℝ) : List ClaimBox :=
  if h : ξ.1 ∈ csqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1 ∧ ξ.2 ∈ csqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1 ∧
      η ∈ Ioc C.ηlo C.ηhi then Classical.choose (C.adm ξ.1 h.1 ξ.2 h.2.1 η h.2.2)
  else []

theorem cellBoxes_spec (C : ClaimCell κ c) {ξ : Pt × Pt} {η : ℝ}
    (h : ξ.1 ∈ csqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1 ∧ ξ.2 ∈ csqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1 ∧
      η ∈ Ioc C.ηlo C.ηhi) :
    ClaimBox.Exclusive (cellBoxes C ξ η) ∧
      (∀ b ∈ cellBoxes C ξ η, ∀ Dsz, C.Dlo ≤ Dsz → (∀ D' ∈ C.Dhi, Dsz ≤ D') →
        ClaimBox.Admissible κ c b ξ.1 ξ.2 η Dsz) ∧
      C.Ψ ≤ ((cellBoxes C ξ η).map fun b => b.D.Psi C.Dlo C.Dhi).sum := by
  unfold cellBoxes
  split_ifs
  exact Classical.choose_spec (C.adm ξ.1 h.1 ξ.2 h.2.1 η h.2.2)

/-- The sum over a list of boxes of `P_D(E')`. -/
def boxSum (bs : List ClaimBox) (D : ℝ) : ℝ≥0∞ :=
  (bs.map fun b => ENNReal.ofReal (b.D.probE D)).sum

/-- The term of one cell in the minorant. -/
def cellFun (C : ClaimCell κ c) (ξ : Pt × Pt) (η D : ℝ) : ℝ≥0∞ :=
  C.region.indicator (fun p => boxSum (cellBoxes C p.1 p.2.1) p.2.2) (ξ, η, D)

open Classical in
/-- The minorant `g` of `le_lintegral_farLast3_level` built from the cells, on `Distinct6`. -/
def gFun (cC : ClaimCells κ c) (ξ : Pt × Pt) (η D : ℝ) : ℝ≥0∞ :=
  if Distinct6 ![(0, 0), (1, 0), ξ.1, ξ.2] then (cC.cells.map fun C => cellFun C ξ η D).sum
  else 0

/-- The cell conditions at a point of the region. -/
theorem cond_of_mem_region (C : ClaimCell κ c) {ξ : Pt × Pt} {η : ℝ}
    (hξ : ξ ∈ sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) (hη : η ∈ Ioc C.ηlo C.ηhi)
    (h1 : euclidDist ξ.1 (0, 0) ≤ 1) (h2 : euclidDist ξ.2 (0, 0) ≤ 1) :
    ξ.1 ∈ csqr C.x1 C.y1 C.h ∩ cdisk (0, 0) 1 ∧ ξ.2 ∈ csqr C.x2 C.y2 C.h ∩ cdisk (0, 0) 1 ∧
      η ∈ Ioc C.ηlo C.ηhi :=
  ⟨⟨WP_T7.sqr_subset_csqr _ _ _ hξ.1, h1⟩, ⟨WP_T7.sqr_subset_csqr _ _ _ hξ.2, h2⟩, hη⟩

/-- The term of a cell is at most `claimLam` at the points of the open unit disks with
`Distinct6`. -/
theorem cellFun_le (hκ : 0 < κ) (C : ClaimCell κ c) {ξ : Pt × Pt}
    (h1 : euclidDist ξ.1 (0, 0) < 1) (h2 : euclidDist ξ.2 (0, 0) < 1)
    (hd : Distinct6 ![(0, 0), (1, 0), ξ.1, ξ.2]) {η : ℝ} (hη : 0 < η) {D : ℝ} (hD : 0 < D)
    (ω : ℝ) (hr : (ξ, η, D) ∈ C.region) :
    boxSum (cellBoxes C ξ η) D ≤ claimLam κ c (vPt D ω ξ.1 ξ.2) (2 * κ * D * η) := by
  obtain ⟨hξ, hη', hDb⟩ := hr
  have hc := cond_of_mem_region C hξ hη' h1.le h2.le
  obtain ⟨hex, hadm, -⟩ := cellBoxes_spec C hc
  exact sum_probE_le_claimLam hκ hη.le hD ω h1 h2 hd hex fun b hb =>
    hadm b hb D hDb.1.le hDb.2

/-- **`g ≤ Φ`** (`hg` of `le_lintegral_farLast3_level`). -/
theorem gFun_le (hκ : 0 < κ) (cC : ClaimCells κ c) (ξ : Pt × Pt)
    (h1 : euclidDist ξ.1 (0, 0) < 1) (h2 : euclidDist ξ.2 (0, 0) < 1) (η : ℝ) (hη : 0 < η)
    (D : ℝ) (hD : 0 < D) (ω : ℝ) :
    gFun cC ξ η D ≤ claimLam κ c ![D • rot ω ξ.1, D • rot ω ξ.2, D • rot ω (1, 0)]
      (2 * κ * D * η) := by
  unfold gFun
  split_ifs with hd
  · exact WP_T7.list_sum_indicator_le cC.cells (fun C => C.region)
      (fun C p => boxSum (cellBoxes C p.1 p.2.1) p.2.2) cC.disj (ξ, η, D) _
      fun C _ hr => cellFun_le hκ C h1 h2 hd hη hD ω hr
  · exact bot_le

/-! ### The integral of the minorant -/

/-- The size integral of one cell (step 8 of the proof of Proposition 5.12). -/
theorem le_lintegral_cellFun (C : ClaimCell κ c) {ξ : Pt × Pt}
    (hS : ξ ∈ cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1) (η : ℝ) :
    ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
        (fun _ => ENNReal.ofReal C.Ψ) (ξ, η) ≤
      ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (2 * D ^ 6) * cellFun C ξ η D := by
  by_cases hm : (ξ, η) ∈ (sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi
  · rw [indicator_of_mem hm]
    obtain ⟨hξ, hη⟩ := hm
    have hc := cond_of_mem_region C hξ hη hS.1 hS.2
    obtain ⟨-, hadm, hΨ⟩ := cellBoxes_spec C hc
    set bs := cellBoxes C ξ η with hbs
    set bin := {D : ℝ | C.Dlo < D ∧ ∀ D' ∈ C.Dhi, D ≤ D'} with hbin
    have hfun : ∀ D, ENNReal.ofReal (2 * D ^ 6) * cellFun C ξ η D =
        bin.indicator (fun D => ENNReal.ofReal (2 * D ^ 6) * boxSum bs D) D := by
      intro D
      by_cases hD : D ∈ bin
      · rw [indicator_of_mem hD, cellFun, indicator_of_mem
          (show (ξ, η, D) ∈ C.region from ⟨hξ, hη, hD⟩)]
      · rw [indicator_of_notMem hD, cellFun, indicator_of_notMem
          (fun (h : (ξ, η, D) ∈ C.region) => hD h.2.2), mul_zero]
    have hsub : bin ⊆ Ioi (0 : ℝ) := fun D hD => C.D_pos.1.trans hD.1
    simp_rw [hfun]
    rw [lintegral_indicator (measurableSet_setOf_bin C.Dlo C.Dhi),
      Measure.restrict_restrict (measurableSet_setOf_bin C.Dlo C.Dhi), inter_eq_left.mpr hsub]
    have hb : ∀ b ∈ bs, ∫⁻ D in bin, ENNReal.ofReal (2 * D ^ 6) *
        ENNReal.ofReal (b.D.probE D) = ENNReal.ofReal (b.D.Psi C.Dlo C.Dhi) := by
      intro b hb'
      obtain ⟨hr, hk, hk2⟩ :=
        limits_of_claimAdm (hadm b hb' C.Dlo le_rfl fun D' hD' => (C.D_pos.2 D' hD').le)
      exact lintegral_bin_probE b.D C.D_pos.1.le C.Dhi (fun D hD => (C.D_pos.2 D hD).le) hr hk hk2
    calc ENNReal.ofReal C.Ψ
        ≤ ENNReal.ofReal (bs.map fun b => b.D.Psi C.Dlo C.Dhi).sum := ENNReal.ofReal_le_ofReal hΨ
      _ ≤ (bs.map fun b => ENNReal.ofReal (b.D.Psi C.Dlo C.Dhi)).sum :=
          WP_T7.ofReal_list_sum_le_sum bs _
      _ = (bs.map fun b => ∫⁻ D in bin, ENNReal.ofReal (2 * D ^ 6) *
            ENNReal.ofReal (b.D.probE D)).sum := by
          congr 1
          exact List.map_congr_left fun b hb' => (hb b hb').symm
      _ ≤ ∫⁻ D in bin, (bs.map fun b => ENNReal.ofReal (2 * D ^ 6) *
            ENNReal.ofReal (b.D.probE D)).sum := WP_T7.list_sum_le_lintegral _ bs _
      _ = ∫⁻ D in bin, ENNReal.ofReal (2 * D ^ 6) * boxSum bs D := by
          congr 1
          funext D
          unfold boxSum
          rw [WP_T7.list_mul_sum]
  · rw [indicator_of_notMem hm]
    exact bot_le

/-- The integral of the indicator of one cell over `ξ` and `η`. -/
theorem lintegral_cell_indicator (C : ClaimCell κ c) :
    ENNReal.ofReal (C.μ1 * C.μ2 * (C.ηhi - C.ηlo) * C.Ψ) ≤
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ),
        ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
          (fun _ => ENNReal.ofReal C.Ψ) (ξ, η) := by
  set Q := sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h with hQ
  have hQm : MeasurableSet Q :=
    (WP_T7.measurableSet_sqr _ _ _).prod (WP_T7.measurableSet_sqr _ _ _)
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

/-- **The sum (5.7) is at most the integral of the minorant.** -/
theorem value_le_integral (hκ : 0 < κ) (cC : ClaimCells κ c) :
    ENNReal.ofReal cC.value ≤ ENNReal.ofReal (Real.pi * κ / 2) *
      ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ), ∫⁻ D in Ioi (0 : ℝ),
        ENNReal.ofReal (2 * D ^ 6) * gFun cC ξ η D := by
  have hS : MeasurableSet (cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1 : Set (Pt × Pt)) :=
    (WP_N3a.measurableSet_cdisk _ _).prod (WP_N3a.measurableSet_cdisk _ _)
  unfold ClaimCells.value
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  set L := cC.cells
  set G : Pt × Pt → ℝ → ℝ≥0∞ := fun ξ η => (L.map fun C =>
    ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
      (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)).sum with hG
  have hpt : ∀ ξ ∈ cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, Distinct6 ![(0, 0), (1, 0), ξ.1, ξ.2] →
      ∀ η : ℝ, G ξ η ≤ ∫⁻ D in Ioi (0 : ℝ), ENNReal.ofReal (2 * D ^ 6) * gFun cC ξ η D := by
    intro ξ hξ hd η
    simp only [gFun, hd, ↓reduceIte]
    simp_rw [WP_T7.list_mul_sum]
    exact (WP_T7.list_sum_le_sum L fun C _ => le_lintegral_cellFun C hξ η).trans
      (WP_T7.list_sum_le_lintegral _ L _)
  calc ENNReal.ofReal (L.map fun D => D.μ1 * D.μ2 * (D.ηhi - D.ηlo) * D.Ψ).sum
      ≤ (L.map fun C => ENNReal.ofReal (C.μ1 * C.μ2 * (C.ηhi - C.ηlo) * C.Ψ)).sum :=
        WP_T7.ofReal_list_sum_le_sum L _
    _ ≤ (L.map fun C => ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ),
          ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
            (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)).sum :=
        WP_T7.list_sum_le_sum L fun C _ => lintegral_cell_indicator C
    _ ≤ ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, (L.map fun C => ∫⁻ η in Ioi (0 : ℝ),
          ((sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi).indicator
            (fun _ => ENNReal.ofReal C.Ψ) (ξ, η)).sum := WP_T7.list_sum_le_lintegral _ L _
    _ ≤ ∫⁻ ξ in cdisk (0, 0) 1 ×ˢ cdisk (0, 0) 1, ∫⁻ η in Ioi (0 : ℝ), G ξ η :=
        lintegral_mono fun ξ => WP_T7.list_sum_le_lintegral _ L _
    _ ≤ _ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hS, ae_restrict_of_ae ae_distinct6_shape] with ξ hξ hd
        exact lintegral_mono fun η => hpt ξ hξ hd η

end ClaimS4

end

end TSPConstantL2
