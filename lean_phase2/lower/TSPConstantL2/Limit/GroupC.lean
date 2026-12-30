/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Group
import TSPConstantL2.Claim.Term

/-!
# The group term `W_C` of the claims

Frozen definitions of phase 2 (`lean_lower2/PLAN.md` Section 3.5, label W1): the group term
`Δ'(G) - C(G)` of four plane points and `W_C` in the shape form (5.8) of Lemma 5.13 of the proof
note. They are the phase-1 `chi4` and `W_def` (`TSPConstant.Limit.Group`) with the claim
`NearData.claimTerm` in place of the degree term `NearData.degTerm`; `U4`, `shapeD4` and the
coordinates are those of phase 1.

On a closed group every pair is mutual, the third nearest point of `x` is its farthest point in
the group and the triples of `𝓕⁺` inside the group follow from the farthest points (Lemma 5.13), so
the claims computed on the four points alone (`sampleNear` of their `4 × 4` distance matrix) are the
claims of Definition 5.2 computed in `𝒫 ∪ G`. The group of size `r` has term `r Δ*_C(-c/r)`
(`C` is homogeneous of degree 1 in `w`), so `r⁵ χ₄^C = r⁶ Δ*_C`.

`WC_def` is a Bochner integral, as `W_def` is; the proof of `le_liminf_groupSumC` (label W4) and the
soundness of the W_C checker need its integrability, which gives a lower bound `Wb ≤ WC_def κ₀ c₀`
its intended meaning.
-/

open MeasureTheory Set

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-- The group term `Δ'(G) - C(G)` of four plane points (Definition 5.2), computed with the phase-1
definitions on `Fin 4` and the claim of Definition 5.1. -/
def chi4C (κ c : ℝ) (x : Fin 4 → Pt) : ℝ :=
  let d : Fin 4 → Fin 4 → ℝ := fun i j => euclidDist (x i) (x j)
  pathMin (wPair κ c d) Finset.univ -
    ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ Finset.univ), minExcess d (pot κ c d) S -
    ∑ i, (sampleNear d).claimTerm (wPair κ c d) i

/-- **`W_C` in the shape form (5.8)** (Lemma 5.13), the interface object of the group term of
phase 2. -/
def WC_def (κ c : ℝ) : ℝ :=
  Real.pi / 2 * ∫ p in shapeD4, ∫ r in Ioi (0 : ℝ),
    r ^ 5 * chi4C κ c ![(0, 0), (r, 0), r • p.1, r • p.2] *
      Real.exp (-(r ^ 2 * U4 ![(0, 0), (1, 0), p.1, p.2]))

end

end TSPConstantL2
