/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPMainL2.B3
import TSPMainL2.MW
import TSPConstantL2.Lower.Numbers

/-!
# Reduction of the final theorems to the bounds of the new terms

With the phase-1 term theorems `m06656_J`, `m06656_T`, `m06656_T2`, `m06656_T3` (copied into
`TSPMainL2/B3.lean`) and, for the milestone, `m06656_M`, `m06656_W` (`TSPMainL2/MW.lean`), the
targets of phase 2 follow from one bound per new term (`TSPConstantL2/Lower/Numbers.lean`):

* `expectedTourLength_ge_06690_of_new`: `G ≥ 0.00313`, `C ≥ 0.00202`, `W_C ≥ 0.000186` give
  `0.6690`;
* `expectedTourLength_ge_06682_of_new`: `G ≥ 0.003125` gives the milestone `0.6682`.

Cluster only (imports the 1,540 shards of `B₃` and the 915 shards of `M` and `W`); on the Mac the
proofs were checked against axioms with the statements of the phase-1 term theorems
(`RECORD.md`, stub test of stage S0).
-/

open Filter

namespace TSPMainL2

open TSPConstant TSPConstantL2

/-- `0.6690` from the bounds of the three new terms and the phase-1 term theorems of `B₃`. -/
theorem expectedTourLength_ge_06690_of_new
    (hG : ∃ A : GapData2 kappa0 c0, (313 : ℝ) / 10 ^ 5 ≤ A.value)
    (hC : ∃ C : ClaimCells kappa0 c0, (202 : ℝ) / 10 ^ 5 ≤ C.value)
    (hW : (186 : ℝ) / 10 ^ 6 ≤ WC_def kappa0 c0) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6690 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  expectedTourLength_ge_06690_of_bounds WP_N10d.m06656_J WP_N10d.m06656_T WP_N10d.m06656_T2
    WP_N10d.m06656_T3 hG hC hW

/-- The milestone `0.6682` from the bound of the gap term and the phase-1 term theorems of `B₃`,
`M` and `W`. -/
theorem expectedTourLength_ge_06682_of_new
    (hG : ∃ A : GapData2 kappa0 c0, (3125 : ℝ) / 10 ^ 6 ≤ A.value) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6682 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  expectedTourLength_ge_06682_of_bounds WP_N10d.m06656_J WP_N10d.m06656_T WP_N10d.m06656_T2
    WP_N10d.m06656_T3 hG WP_N10d.m06656_M WP_N10d.m06656_W

end TSPMainL2
