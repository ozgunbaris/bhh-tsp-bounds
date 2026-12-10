/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Closed.Plane

/-!
# The cell form of Proposition 6.5

Helper module of `Terms/Closed` (package WP-T3). A finite family of pairwise disjoint cells
(`TCells`, Proposition 6.7, `prop:Tcells`) defines the step function `cellFun`, which is bounded at
each point of a cell by the value of admissible data (`cellFun_adm`), and whose integral over
`D × (0,∞)` times `4πκ` is at least the value `4πκ ∑ h² (ζ_hi - ζ_lo) Ψ` of the family
(`ofReal_value_le`, paper:981 and paper:999).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T3

variable {κ c : ℝ}

/-- The step function of a family of cells: `Ψ` of the cell that contains the point. -/
def cellFun (cT : TCells κ c) (p : Pt × ℝ) : ℝ≥0∞ :=
  (cT.cells.map fun C => C.region.indicator (fun _ => ENNReal.ofReal C.Ψ) p).sum

theorem measurableSet_region (C : TCell κ c) : MeasurableSet C.region :=
  (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ioc

theorem list_cells_cases :
    ∀ (L : List (TCell κ c)), L.Pairwise (fun C C' => Disjoint C.region C'.region) →
      ∀ p : Pt × ℝ,
        (L.map fun C => C.region.indicator (fun _ => ENNReal.ofReal C.Ψ) p).sum = 0 ∨
        ∃ C ∈ L, p ∈ C.region ∧
          (L.map fun C => C.region.indicator (fun _ => ENNReal.ofReal C.Ψ) p).sum =
            ENNReal.ofReal C.Ψ
  | [], _, _ => Or.inl (by simp)
  | C :: L, h, p => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    by_cases hp : p ∈ C.region
    · have hz : (L.map fun C' => C'.region.indicator (fun _ => ENNReal.ofReal C'.Ψ) p).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hx
          exact indicator_of_notMem (fun hp' => Set.disjoint_left.mp (h.1 C' hC') hp hp') _
      exact Or.inr ⟨C, List.mem_cons_self, hp, by rw [indicator_of_mem hp, hz, add_zero]⟩
    · rw [indicator_of_notMem hp, zero_add]
      rcases list_cells_cases L h.2 p with h0 | ⟨C', hC', hp', hs⟩
      · exact Or.inl h0
      · exact Or.inr ⟨C', List.mem_cons_of_mem _ hC', hp', hs⟩

/-- At each point the step function is bounded by the value of admissible data (Proposition 6.7,
paper:986-997). -/
theorem cellFun_adm (cT : TCells κ c) :
    ∀ z ∈ shapeD, ∀ ζ > 0, cellFun cT (z, ζ) ≠ 0 →
      ∃ D : TData, D.Admissible κ c z ζ ∧ cellFun cT (z, ζ) ≤ ENNReal.ofReal D.value := by
  intro z _ ζ _ hne
  rcases list_cells_cases cT.cells cT.disj (z, ζ) with h0 | ⟨C, -, hp, hs⟩
  · exact absurd h0 hne
  · obtain ⟨hz, hζ⟩ := mem_prod.mp hp
    obtain ⟨D, hD, hΨ⟩ := C.adm z hz ζ hζ
    refine ⟨D, hD, ?_⟩
    unfold cellFun
    rw [hs]
    exact ENNReal.ofReal_le_ofReal hΨ

theorem region_subset (C : TCell κ c) : C.region ⊆ shapeD ×ˢ Ioi (0 : ℝ) := fun _ hp =>
  ⟨C.sub hp.1, lt_trans C.ζlo_pos hp.2.1⟩

theorem volume_region (C : TCell κ c) :
    volume C.region = ENNReal.ofReal C.h * ENNReal.ofReal C.h * ENNReal.ofReal (C.ζhi - C.ζlo) := by
  rw [show C.region = (Ico C.x0 (C.x0 + C.h) ×ˢ Ico C.y0 (C.y0 + C.h)) ×ˢ Ioc C.ζlo C.ζhi
    from rfl, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, Real.volume_Ioc, add_sub_cancel_left,
    add_sub_cancel_left]

/-- **The sum over the cells** (paper:999): the value of the family is at most `4πκ` times the
integral of the step function over `D × (0,∞)`. -/
theorem ofReal_value_le (cT : TCells κ c) (hκ : 0 < κ) :
    ENNReal.ofReal cT.value ≤
      ENNReal.ofReal (4 * Real.pi * κ) * ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), cellFun cT p := by
  have hint : ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), cellFun cT p =
      (cT.cells.map fun C => ENNReal.ofReal C.Ψ *
        (ENNReal.ofReal C.h * ENNReal.ofReal C.h * ENNReal.ofReal (C.ζhi - C.ζlo))).sum := by
    unfold cellFun
    rw [lintegral_list_sum_fun _ _ _ fun C _ =>
      measurable_const.indicator (measurableSet_region C)]
    congr 1
    refine List.map_congr_left fun C _ => ?_
    rw [lintegral_indicator_const (measurableSet_region C),
      Measure.restrict_apply (measurableSet_region C), inter_eq_left.mpr (region_subset C),
      volume_region]
  rw [hint]
  unfold TCells.value
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  refine (ofReal_list_sum_le _ _).trans (le_of_eq ?_)
  refine congrArg List.sum (List.map_congr_left fun C _ => ?_)
  have hd : 0 ≤ C.ζhi - C.ζlo := by linarith [C.ζ_lt]
  rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hd), ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow C.h_pos.le]
  ring

end WP_T3

end

end TSPConstant
