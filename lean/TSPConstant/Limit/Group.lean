/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Sample
import TSPConstant.Limit.Pair

/-!
# Closed groups: the integral `W`

Frozen definitions of the interface (BLUEPRINT.md Section 5.3, AP:856-880 and FX:161): the group
term `χ₄` of four plane points (Definition 8.33, `def:group4`), the union area `U₄`
(paper:2642-2647), the shape domain `𝒟₄` (paper:2654) and `W` in the shape form (8.29) of
Lemma 8.41 (`lem:shape4`).

With ties broken by the index, `chi4` depends on the order of the four points on a null set of
shapes (BLUEPRINT.md Section 1.4, item 2); `Distinct6` (six pairwise different distances) is the
label-free condition under which it does not (`chi4_comp_perm` in `Limit/GroupFacts`).

`W_def` is a Bochner integral; `Limit/GroupFacts` proves the integrability that gives the lower
bound `Wb ≤ W_def κ₀ c₀` its intended meaning.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-- The group term `Δ'(G) - M(G)` of four plane points, computed with the Stage 1 definitions on
`Fin 4` (nearest points by `sampleNear`, potentials `κ d₃ + c/2`); it is nonnegative by
`NearData.groupTerm_nonneg`. -/
def chi4 (κ c : ℝ) (x : Fin 4 → Pt) : ℝ :=
  let d : Fin 4 → Fin 4 → ℝ := fun i j => euclidDist (x i) (x j)
  pathMin (wPair κ c d) Finset.univ -
    ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ), minExcess d (pot κ c d) S -
    ∑ i, (sampleNear d).degTerm (wPair κ c d) i

/-- `U₄`: the union of the disks `B(x_i, m_i)`, `m_i` the largest distance from `x_i`
(paper:2642-2647). -/
def U4 (x : Fin 4 → Pt) : ℝ :=
  area (⋃ i, cdisk (x i) (Finset.univ.sup' Finset.univ_nonempty fun j => euclidDist (x i) (x j)))

/-- The domain `𝒟₄` of shapes (paper:2654). -/
def shapeD4 : Set (Pt × Pt) :=
  {p | euclidDist p.1 (0, 0) ≤ 1 ∧ euclidDist p.1 (1, 0) ≤ 1 ∧ euclidDist p.2 (0, 0) ≤ 1 ∧
    euclidDist p.2 (1, 0) ≤ 1 ∧ euclidDist p.1 p.2 ≤ 1}

/-- **`W` in the shape form (8.29)**, the interface object of the group term: the group of size
`r` has term `r Δ*(-c/r)` (paper:2693), so `r⁵ χ₄ = r⁶ Δ*`. -/
def W_def (κ c : ℝ) : ℝ :=
  Real.pi / 2 * ∫ p in shapeD4, ∫ r in Ioi (0 : ℝ),
    r ^ 5 * chi4 κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
      Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))

/-- The six distances of four plane points are pairwise different. -/
def Distinct6 (x : Fin 4 → Pt) : Prop :=
  ∀ i j k l : Fin 4, i < j → k < l → (i, j) ≠ (k, l) →
    euclidDist (x i) (x j) ≠ euclidDist (x k) (x l)

end

end TSPConstant
