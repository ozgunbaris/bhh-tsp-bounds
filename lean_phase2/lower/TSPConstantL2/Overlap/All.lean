/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Basic
import TSPConstantL2.Overlap.Chebyshev
import TSPConstantL2.Overlap.Model
import TSPConstantL2.Overlap.HarrisLoss
import TSPConstantL2.Overlap.HarrisLossBox
import TSPConstantL2.Overlap.Average
import TSPConstantL2.Overlap.Mixing
import TSPConstantL2.Overlap.Discs
import TSPConstantL2.Overlap.Table
import TSPConstantL2.Overlap.BoxDiscs
import TSPConstantL2.Overlap.Polar
import TSPConstantL2.Overlap.Sector
import TSPConstantL2.Overlap.Mixture
import TSPConstantL2.Overlap.LensCalc
import TSPConstantL2.Overlap.LemmaA
import TSPConstantL2.Overlap.Bridge

/-!
# The overlap correction of the gap term (stage S1, statements O1 to O9)

Mathematics of `lean_lower2/PLAN.md` Section 3.3, record `lean_lower2/RECORD_S1_overlap.md`:
* `Overlap.Basic`: Poisson masses, `cdf`, `sf`, splitting of a Poisson count;
* `Overlap.Chebyshev`: Lemma O1 (exact remainder);
* `Overlap.Model`: the seven-atom model `Phi` and Corollary O1 (`overlap_chain`);
* `Overlap.HarrisLoss`, `Overlap.HarrisLossBox`: Lemma O3 and Corollary O3;
* `Overlap.Average`: Lemma O2; `Overlap.Mixing`: Lemmas O6 and O7 (algebraic part);
* `Overlap.Discs`: Lemma O4(a), O4(b), Lemma O5 (ray intervals), the `R` exclusion of Lemma O7;
* `Overlap.Table`: Proposition O8 (integration step) and Theorem O9 for one sub-cell, against
  `TSPConstantL2.Limit.Gap2`;
* `Overlap.BoxDiscs`: Lemma O4(c), the six discs of a box and a far piece;
* `Overlap.Polar`: Proposition O8 (area of a half-open polar piece);
* `Overlap.Sector`: Lemma O5 (sector areas with sure and possible radial sets) and `ν ≤ σ`;
* `Overlap.Mixture`: the `p₁` average `Gap2.p1Avg` as a mixture over `(a, i)`, the bounds
  `f_i^±` of the shares, and the discs of `Gap2` in the notation of Lemma O4(c);
* `Overlap.LensCalc`, `Overlap.LemmaA`: Lemma A (`A = |B(x, g) \ B(o, r₃)|` nondecreasing in `r₃`
  and in `u`), through the derivative of the phase-1 lens area;
* `Overlap.Bridge`: Lemma O0 (seven-atom law) against `Gap2.atomProb` (`atomProb_eq_Phi`,
  `phiAtomLaw`), and `Gap2.pBad23 = Φ` (`pBad23_eq_Phi`).
-/
