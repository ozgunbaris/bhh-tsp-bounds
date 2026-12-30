# Lean 4 proofs of 0.6682 ≤ β ≤ 0.83034 for the Euclidean TSP constant

This folder continues the Lean project in `../lean` (Lean 4.36.0, Mathlib v4.36.0), which proves
0.6656 ≤ β ≤ 0.8356. It holds the proofs for two bounds of the paper of 18 December 2026 in `../phase2`:

```
TSPMainL2.Milestone06682.bhh_lower_bound_06682 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : 6682 / 10 ^ 4 ≤ β
TSPMain3.bhh_upper_bound_Y (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 83034000 / 10 ^ 8
```

The paper states the lower bound 0.66905. Lean proves the smaller number 0.6682: it covers the same terms for pairs,
triangles and gaps, but it uses slightly weaker certified values for some of them. The upper bound is the one of the paper.

| Folder | Content |
|---|---|
| `lower` | lower bound 0.6682; uses `../lean` |
| `upper` | checker and theory of the upper bound rule; uses `../lean` |
| `upper_lookahead` | upper bound 0.83034; uses `upper` |

## What Lean trusts

`#print axioms` (files `lower/print_axioms.lean`, `upper_lookahead/print_axioms.lean`) gives `propext`,
`Classical.choice`, `Quot.sound` and the `native_decide` axioms of the finite computations: one for the upper bound
(`TSPShards3.Upper.certifyY_6x10`) and one for each of the 4,499 certificate files of the lower bound. These computations rest on the
Lean compiler and runtime, all other steps on the kernel. The sources contain no `sorry`. Both theorems assume
that β is the limit of Beardwood, Halton and Hammersley (`IsBHHConstant`).

## How the proofs were checked

- Upper bound, 24 to 28 December 2026: complete build on one GPU server, 90 hours for the 6 x 10 computation,
  largest memory 79 GB.
- Lower bound, 23 to 29 December 2026: the certificate files were built in parts on several servers. A final job on
  29 December took over the compiled files, compared their checksums and the Lean environment, compiled the remaining six
  modules (with `lean` directly, because Lake did not accept the transported files: only the checksum of a shared library differed)
  and printed the statements and the axioms. No single machine has run the complete build in one piece.

## Building

```
cd upper_lookahead && lake exe cache get && lake build TSPMain3 && lake env lean print_axioms.lean
cd lower && lake exe cache get && lake build TSPMainL2.Milestone06682 && lake env lean print_axioms.lean
```

Both commands need days on a server. Small instances build in a short time: `lake build TSPAudit3` in
`upper_lookahead` and `lake build TSPMainSmallL2.Lower` in `lower`.

The Lean code was developed with frontier AI models directed by the authors. It has not been peer reviewed.
