/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Sample
import TSPConstantL2.Claim.Term

/-!
# Sample sums of the claim term and of its group term

Frozen definitions of phase 2 (`lean_lower2/PLAN.md` Sections 2.2, 3.4 and 3.5): for a distance
matrix `d` on `n` points, with the nearest points of `sampleNear d` and the potentials
`pot κ c d = κ d₃ + c/2` of phase 1 (`TSPConstant.Limit.Sample`),
* `claimSum κ c d`: the sum of the claims `C(u)` over `V_X` (`nearFull`), which replaces the phase-1
  `degSum` (the sum of the degree terms `M(u)`);
* `groupSumC κ c d`: the sum of the group terms `Δ'(G) - C(G)` over the closed groups, which
  replaces the phase-1 `groupSum` (`Δ'(G) - M(G)`).

The pathwise inequality of phase 2 (`pathwise_B5C`, Theorem 5.4 and Lemma 5.6 of the proof note)
has these two sums in place of `degSum` and `groupSum`; the other sums (`famSum`, `gapSum`, the
potentials and `pairSum`) are those of phase 1.
-/

namespace TSPConstantL2

open TSPConstant

noncomputable section

variable {n : ℕ}

/-- The sum of the claims `C(u)` of Mfc.5t over `V_X` (Definition 5.1, Theorem 5.4). -/
def claimSum (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ u ∈ (sampleNear d).nearFull, (sampleNear d).claimTerm (wPair κ c d) u

/-- The group term `Δ'(G) - C(G)` of a set `G` (Definition 5.2, the summand of `groupSumC`). -/
def groupTermC (κ c : ℝ) (d : Fin n → Fin n → ℝ) (G : Finset (Fin n)) : ℝ :=
  pathMin (wPair κ c d) G -
    ∑ S ∈ (sampleNear d).famPlus.filter (· ⊆ G), minExcess d (pot κ c d) S -
    ∑ x ∈ G, (sampleNear d).claimTerm (wPair κ c d) x

/-- The sum of the group terms `Δ'(G) - C(G)` over the closed groups (Theorem 5.4). -/
def groupSumC (κ c : ℝ) (d : Fin n → Fin n → ℝ) : ℝ :=
  ∑ G ∈ (sampleNear d).groups, groupTermC κ c d G

/-- The claim sum is nonnegative (Lemma 5.3(a)). -/
theorem claimSum_nonneg (κ c : ℝ) (d : Fin n → Fin n → ℝ) : 0 ≤ claimSum κ c d :=
  Finset.sum_nonneg fun u _ =>
    NearData.claimTerm_nonneg (excess_nonneg d (pot κ c d)) u

end

end TSPConstantL2
