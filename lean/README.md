# Lean 4 proof of 0.6656 ≤ β ≤ 0.8356 for the Euclidean TSP constant

This folder is the Lean 4 project (Lean 4.36.0, Mathlib v4.36.0) that proves both bounds of the paper
*Bounds 0.6656 ≤ β ≤ 0.8356 for the Euclidean traveling salesman constant* (Özgün Barış Kır and Bora
Çetin, 28 November 2026, revised 30 November 2026). The two main theorems are

```
TSPMain.bhh_lower_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : 6656 / 10 ^ 4 ≤ β
TSPMain.bhh_upper_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 8356 / 10 ^ 4
```

`BHHBounds.IsBHHConstant`, `BHHBounds.expectedTourLength` and `BHHBounds.tourLength` are defined in
`TSPConstant/OKeefe/Defs.lean`, a copy of `BHHBounds/Defs.lean` of D. O'Keefe's repository
[travelling-salesman-constant-bounds](https://github.com/devinokeefe/travelling-salesman-constant-bounds)
at commit `a05881d` (MIT licence, `LICENSE-OKeefe`); the copy differs only in its header comment and two
style-lint options. `IsBHHConstant β` says that for every sequence of independent uniform points of
`[0, 1]²` the shortest tour length through the first `n` points divided by `√n` tends to `β` almost
surely.

## Axioms

`#print axioms` gives:

- `TSPMain.bhh_lower_bound`: `propext`, `Classical.choice`, `Quot.sound` and the 2,474 axioms
  `TSPShards.Lower.<family>.s<k>._native.native_decide.ax_1_1` of the certificate shards (J 180, T 1,011,
  T2 95, T3 254, A 19, M 839, W 76);
- `TSPMain.bhh_upper_bound`: `propext`, `Classical.choice`, `Quot.sound` and
  `TSPShards.Upper.certifySpur_08356._native.native_decide.ax_1_1`.

Each shard axiom records one `native_decide` evaluation of a finite certificate check (the `TSPCheck`
library, compiled with `precompileModules = true`). These evaluations rest on the Lean compiler and
runtime, not on the kernel; every other step uses only the three standard axioms. The sources contain no
`sorry`, no `axiom` declaration and no `implemented_by`, `extern`, `csimp` or `unsafe` definition. The
audit files `scratch/WP-N10d/LowerAudit06656.lean` and `scratch/INTEGRATION_5/UpperAudit.lean` fix the
statements and the exact axiom lists with `#guard_msgs`, so they fail to compile if either changes.

## Building and checking

```
lake exe cache get
lake build TSPMain.Lower
lake env lean scratch/WP-N10d/LowerAudit06656.lean
lake build TSPShards.Upper.F08356
lake build TSPShards.Upper.I08437 TSPMain.Upper
lake env lean scratch/INTEGRATION_5/UpperAudit.lean
```

The shard builds are large: the lower bound took about 4,100 CPU-hours (96 hours on 44 cores of an AMD
Threadripper 7960X, 48 GB of memory reserved) and the upper shard `TSPShards.Upper.F08356` about 445 CPU-hours
(39.5 hours on 12 threads of an Intel i7-6850K, 105 GB of memory). The default targets
(`TSPConstant`, `TSPCheck`, `TSPShardsSmall`, `TSPMainSmall`) build in minutes and check the same
soundness theorems on small instances.

Both bounds were checked on a Linux cluster in a `python:3.12-slim` container with elan and this
folder:

- upper bound, 5 December 2026: `lake build TSPShards.Upper.F08356`, then `lake build
  TSPShards.Upper.I08437 TSPMain.Upper` ("Build completed successfully (18605 jobs)"), then the upper
  audit file, exit code 0;
- lower bound, 6 to 10 December 2026: `lake build TSPMain.Lower` ("Build completed successfully
  (24441 jobs)"), then the lower audit file, exit code 0. In the first build 16 shards of the M term
  (`TSPShards.Lower.MQh6.S126` to `S130`, `S143` to `S147`, `S162` to `S164`, `S181`, `S182`, `S200`)
  failed, because the bounds taken from the paper's program exceeded the values of the Lean check on
  those ranges by more than the planned slack of 1e-4. Their bounds were set to 0 and the build was
  completed; with this change the certificate's total is `B = 0.6656090670`, still above `0.6656`.

The modules that `TSPMain.Upper` imports are unchanged between the two checked source trees.

`scripts/gen_shards.py` generated the shard modules and the data blocks of `TSPMain/Lower.lean` from
bound files of the paper's program that are not part of this folder; the shard theorems themselves
carry their bounds as bit patterns of doubles, so no file outside this folder is needed to check them.
`cluster/make_lean_job.py` wrote the cluster jobs.

The theorems below were the first part of the formalization: every inequality about a single tour that
the lower bound uses, with the three standard axioms only.

## Statements

All statements hold for any symmetric function `d` on the points, in particular for Euclidean
distance, and for any potentials `y`. A tour through the points `Fin n` is a permutation `σ`, and
`tourLen d σ` is the length of the closed tour that visits `σ 0, σ 1, …, σ (n-1)`
(`tourLen_eq_pairSum`: the sum of `d` over the tour edges). The excess of a pair is
`w(u,v) = (y u + y v - d u v)₊` and its gap is `z(u,v) = (d u v - y u - y v)₊`.

| Lean theorem | Paper | Statement |
|---|---|---|
| `tourLen_ge_of_disjoint_triples` | Lemma 3.1 | `n ≥ 4`, pairwise disjoint triples: `tourLen ≥ 2∑y − ∑w + ∑ min w` |
| `tourLen_ge_closedTriples` | Theorem 4.1, Step 1 | the same with the closed triples |
| `lpCost_ge_of_linked_triples` | Remarks 3.2, 8.2(b) | the same for every point of the linear program with degree two, `0 ≤ x ≤ 1`, at most two edges inside each triple and at most three among the four points of two triples with a common pair |
| `tourLen_ge_of_linked_triples` | Lemma 8.1 | `n ≥ 5`, triples each of which shares a pair with at most one other |
| `NearData.famPlus_link` | Lemma 8.5(c) | the family 𝓕⁺ of triples with two closed vertices satisfies the hypothesis of Lemma 8.1 |
| `NearData.closedTriples_disjoint` | Lemma 2.3(a) | different closed triples have no common point |
| `lpCost_ge_with_gaps`, `tourLen_ge_with_gaps`, `tourLen_ge_B4` | Remark 8.20, Lemma 8.19 | adds half the sum over the points of the two smallest gaps |
| `NearData.eq_insert_n3`, `NearData.groups_disjoint` | Lemma 8.34(a) | a closed group is each of its points with its three nearest points; closed groups are disjoint |
| `NearData.subset_group_of_isClosedIn`, `NearData.subset_group` | Lemma 8.34(c) | a triple with a closed vertex in a group, or of 𝓕⁺ with two points in a group, lies in the group |
| `NearData.exists_assignment`, `NearData.goodPair_inj` | Lemma 8.36 | every triple of 𝓕⁺ receives a pair outside the tour by the rule of the lemma, different pairs for different triples |
| `joint_tour`, `joint_tour_pairSum` | Theorem 8.38, (8.25) | `n ≥ 5`: the excess of the pairs outside the tour is at least `∑ γ_S + ∑ (Δ'(G) − M(G)) + ∑ M(u)` |
| `tourLen_ge_B5` | Lemma 8.48 | `n ≥ 5`: the inequality behind the bound B₅, with all five families of terms |
| `tourLen_ge_B5_sample` | Lemma 8.48 | the same with every quantity computed from the point set itself (`Sample.lean`) |
| `NearData.card_famPlus_pair_le`, `NearData.three_mul_sum_minPair_le` | Lemma 8.5(a), Theorem 8.49 Step 4 | a pair lies in at most two triples of 𝓕⁺, so `3 ∑ γ_S ≤ 2 ∑ w` |
| `four_mul_pathMin_le`, `exists_pathPairs` | Lemma 8.35(a), (b) | `Δ(G)` is at most half the sum of `w` over the six pairs; two triples in `G` get different pairs of a path |
| `NearData.sum_minPair_add_sum_degTerm_le_pathMin` | Lemma 8.37 | `∑ γ_S + M(G) ≤ Δ(G)` for a closed group, so the group term `Δ'(G) − M(G)` is nonnegative |
| `NearData.groupTerm_nonneg`, `NearData.four_mul_groupTerm_le`, `NearData.sum_groupTerm_le`, `NearData.sum_groupTerm_le_mul_sum` | Lemma 8.40(a), (c) | bounds of the group terms by the excesses and by `κ ∑ d₃` (the parts without expectations) |
| `NearData.degTerm_le_of_mem_n3`, `NearData.sum_degTerm_le_mul_sum` | (8.17), Lemma 8.26(a) | `M(u) ≤ w(u,p)/2 ≤ (3/2) κ d₃(u)` and the sum over `V_X` (the part without expectations) |

`NearData.joint_abstract` proves Theorem 8.38 for any symmetric relation in place of the tour edges,
provided every point has at most two neighbours and there is no triangle and no cycle through four
points; the paper's hypothesis (at most two of the three pairs of every three-point set and at most
three of the six pairs of every four-point set) is equivalent, since four edges among four points
contain a cycle.

## From the paper's nearest points to `NearData`

The theorems take the nearest points as a structure `NearData` (`Families.lean`): for each point
`x` of the tour, a set `n2 x` and a set `n3 x` of points of the tour, and an order `δ x` of the
points as seen from `x`, such that `x ∉ n3 x`, `n2 x ⊆ n3 x`, `n2 x` has at most two points, and
every point of `n2 x` (of `n3 x`) comes strictly before every other point of the tour.

The paper's setting is an instance. Let 𝒳 ⊂ ℝ² be locally finite with all distances different, let
`Fin n` list the points of a finite set X ⊂ 𝒳, let N₂(x) and N₃(x) be the two and three nearest
points of x in 𝒳 \ {x}, and put `n2 x = N₂(x) ∩ X`, `n3 x = N₃(x) ∩ X`, `δ x p = |x − p|`.

1. `x ∉ n3 x`, `n2 x ⊆ n3 x` and `card (n2 x) ≤ 2` hold because N₃(x) ⊂ 𝒳 \ {x}, N₂(x) ⊂ N₃(x)
   and N₂(x) has two points.
2. A point z of X with z ≠ x outside N₂(x) satisfies |x − z| ≥ d₃(x) > d₂(x) ≥ |x − p| for
   every p ∈ N₂(x); the same argument with d₃ gives the property of `n3`.
3. For a three-point set S ⊂ X, the set `insert v (n2 v)` has three points only when N₂(v) ⊂ X, so
   `IsClosedIn v S` holds exactly when N₂(v) = S \ {v}, the paper's closed vertex. Hence
   `famPlus` is 𝓕⁺_X and `closedTriples` is the set of closed triples in X.
4. `n3 x = G.erase x` for a four-point set G forces N₃(x) ⊂ X and N₃(x) = G \ {x}, so `groups`
   is 𝒢_X; in the same way `nearFull` is V_X.
5. For u ∈ V_X the set `n3 u` is N₃(u), so `degTerm w u` is M(u); `minPair w S` is γ_S and
   `pathMin w G` is Δ(G).

The bounds of Lemma 8.26(a) take the third nearest distance as a function `τ` with three
hypotheses: `τ ≥ 0`, `τ p ≤ 2 τ u` for each of the three nearest points `p` of `u`, and the
potentials `y = κ τ + c/2`. The paper's `d₃` satisfies them, because `u` and the other two of its
three nearest points lie within `2 d₃(u)` of `p`.

For a finite point set considered on its own, `sampleNear d` (`Sample.lean`) is an instance with
the nearest points of each point computed from the set, ties broken by the index, and `δ` the rank
in that order, so no assumption on different distances is needed.

## Files

| File | Content |
|---|---|
| `TSPConstant/Tour.lean` | tours, edge matrix, two edges at every point, subtour constraints |
| `TSPConstant/Triples.lean` | pair inequality (weak duality), charging of unused pairs to triples, Lemmas 3.1 and 8.1 |
| `TSPConstant/Families.lean` | nearest-point data, closed vertices, 𝓕⁺, closed groups, Lemmas 2.3(a), 8.5(c), 8.34, 8.36 |
| `TSPConstant/Joint.lean` | degree terms, paths through four points, Theorem 8.38 for a general edge relation |
| `TSPConstant/Gaps.lean` | gaps, Lemma 8.19 and Remark 8.20 |
| `TSPConstant/Combined.lean` | tour edges, Theorem 8.38 for tours, Lemma 8.48, the statements in the paper's form |
| `TSPConstant/Sample.lean` | nearest points and third nearest distance of a finite point set, Lemma 8.48 for it |
| `TSPConstant/Support.lean` | Lemmas 8.5(a), 8.26(a), 8.35, 8.37 and 8.40(a), (c) without expectations |
| `TSPConstant/OKeefe/Defs.lean`, `TSPConstant/OKeefe/Asymptotics.lean` | definitions of the tour length and of β, and the passage from expected tour lengths to β, copied from D. O'Keefe's BHHBounds (MIT license, see `LICENSE-OKeefe`) |
| `TSPConstant/Audit.lean` | axiom check of the main theorems |

## Building

With [elan](https://github.com/leanprover/elan) installed:

```bash
lake exe cache get
lake build
```

The first command downloads the compiled Mathlib (about 7 GB); the build of this project then takes
about 30 seconds on a laptop.

## License and credits

The project is released under the MIT license in `LICENSE`. `TSPConstant/OKeefe/` contains files
of D. O'Keefe's Lean project BHHBounds, version 2.0.0
(https://github.com/devinokeefe/travelling-salesman-constant-bounds), with the changes needed for
Lean 4.36.0 and Mathlib v4.36.0, and the other files that copy or adapt proofs of BHHBounds name
them in their headers. These parts remain under the MIT license of BHHBounds in `LICENSE-OKeefe`.

## Use of AI tools

AI tools by Anthropic (Claude) were used to write the Lean code. The authors bear full
responsibility for its content.
