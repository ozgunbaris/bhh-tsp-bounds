/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Sample
import TSPConstant.Support

/-!
# Sample sums of a distance matrix

Frozen definitions of the interface (BLUEPRINT.md Section 5.1, AP:50-77). For a symmetric distance
matrix `d` on `n` points they give the potentials `y = κ d₃ + c/2` of the paper (paper:421), the
excess of the pairs, and the five sums of the pathwise inequality of Lemma 8.48: the triple terms
over `𝓕⁺` and over the closed triples, the group terms, the degree terms and the numbers `A(x)`.
The nearest points come from `sampleNear d` (ties broken by the index, `Sample.lean`).

The module imports Stage 1 only, so that the interface objects of `Limit/*` and every Stage 3 file
stay free of the torus model.
-/

namespace TSPConstant

noncomputable section

/-- The potentials `y = κ d₃ + c/2`, computed from the sample (paper:421). -/
def pot (κ c : ℝ) {n : ℕ} (d : Fin n → Fin n → ℝ) : Fin n → ℝ :=
  fun i => κ * third d i + c / 2

/-- The excess of the pairs for these potentials. -/
def wPair (κ c : ℝ) {n : ℕ} (d : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ := excess d (pot κ c d)

variable {n : ℕ}

/-- The sum of the triple terms over `𝓕⁺` (Lemma 8.48). -/
def famSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ S ∈ (sampleNear d).famPlus, minExcess d (pot κ c d) S

/-- The sum of the triple terms over the closed triples (Theorem 4.1, milestone M1). -/
def closedSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ S ∈ (sampleNear d).closedTriples, minExcess d (pot κ c d) S

/-- The sum of the group terms `Δ'(G) - M(G)` over the closed groups. -/
def groupSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ G ∈ (sampleNear d).groups, (pathMin (wPair κ c d) G -
    ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d (pot κ c d) S -
    ∑ x ∈ G, (sampleNear d).degTerm (wPair κ c d) x)

/-- The sum of the degree terms over `V_X`. -/
def degSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u ∈ (sampleNear d).nearFull, (sampleNear d).degTerm (wPair κ c d) u

/-- The sum of the numbers `A_X(x)` (Section 8.5). -/
def gapSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ := ∑ v, sampleA d (pot κ c d) v

end

end TSPConstant
