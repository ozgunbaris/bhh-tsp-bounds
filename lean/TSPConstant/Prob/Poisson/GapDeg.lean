/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Poisson.Basic
import TSPConstant.Prob.Poisson.GapDeg.Count
import TSPConstant.Prob.Poisson.GapDeg.Marked
import TSPConstant.Prob.Poisson.GapDeg.Gap
import TSPConstant.Prob.Poisson.GapDeg.Degree

/-!
# Poisson laws of the gap and degree terms

Owned by WP-P5c (BLUEPRINT.md Section 4.1): Lemma 8.23 (`lem:Gform`), Lemma 8.28 (`lem:counts`),
Lemma 8.29 (`lem:threedisks`) and the inclusion and exclusion sum (8.22) (`eq:pformula`) of
Proposition 8.30 (`prop:Mformula`), each at finite n with its Poisson limit, in the indexing of the
marked-point tools of `Prob/Marked` (`m` free points in a sample of `k + m + 1` points). The
skeleton has no frozen declaration here. The blueprint calls the inclusion and exclusion sum
"(8.21)"; the paper numbers it (8.22) and the formula for `M̄` (8.21).

The results are in four helper modules, which this module imports:

* `Prob/Poisson/GapDeg/Count`: the Poisson limit of WP-P4 for disjoint torus sets indexed by any
  finite type (`tendsto_torPi_countFun_free`), the same for fixed bounded plane sets through the
  representatives `torLift` of the free points (`tendsto_torPi_torLift_free`), and inclusion and
  exclusion over three differences (`toReal_inter_iInter_sdiff`).
* `Prob/Poisson/GapDeg/Marked`: the `K`-th nearest distance at a marked index as a count of the
  other marked points and the free points (`lt_kth_marked_iff`), with the cases of no marked
  point and of one marked point.
* `Prob/Poisson/GapDeg/Gap` (for WP-T6, Proposition 8.24 and (8.15)): Lemma 8.23 on the product
  Poisson law (`sum_guEvent_eq_Gu`, `sum_g0Event_eq_G0`), the finite-n laws with their limits
  `tendsto_torPi_Gu` and `tendsto_torPi_G0`, and the corner sums (8.12) `tendsto_torPi_cell_Gu`,
  `tendsto_torPi_cell_G0`.
* `Prob/Poisson/GapDeg/Degree` (for WP-T7, Propositions 8.30 and 8.32): Lemma 8.29 with a void set
  (`sum_threeEvent_eq`, `tendsto_torPi_threeSets`), the probability `MDisks.probE` of the event
  `E'` and its limit `tendsto_torPi_MDisks`, the size integral `lintegral_bin_probE` (the bin
  integral of `2 D⁶ probE` is `MDisks.Psi`), and Lemma 8.28 at finite n in plane distances
  (`eventually_lt_kth_marked_iff`).
-/
