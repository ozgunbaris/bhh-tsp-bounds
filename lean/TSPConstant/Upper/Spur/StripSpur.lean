/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.Pieces.Arrivals
import TSPConstant.Upper.Spur.StripSpur.Main

/-!
# One strip with spurs (Proposition 9.16)

Interface between WP-U6c and WP-U6d, designed by WP-U6s and owned by WP-U6c
(`lean_work/wp/WP-U6s.md`). It states Proposition 9.16 (`ub:prop:spurstrip`) for a strip
with both neighbours, in the form that the assembly of Theorem 9.11 (`ub:thm:spur`) uses: the
strip and its two neighbours are independent infinite renewal strips (WP-U6a's `iStrip`), the
rule with spurs runs for ever on them, and the statement gives

* the cost `len ω n` of the arrival step `n` (the edges that the rule adds when the vertex
  `w + n` arrives, plus twice the doubled edge if the designated vertex is spurred at this step,
  Step 2 of the proof of Proposition 9.16), with a pointwise bound;
* for every number `K` of the last vertex, a path with spurs through the vertices `0, ..., K`
  (Proposition 9.16(i), (ii) and Step 4 of its proof), whose length plus twice the doubled edges
  is at most the cost of the first `K + 1 - w` steps plus the completion bound of Step 5;
* for every deterministic number `m` of steps, the expected cost of the first `m` steps is at
  most `m g + C` (Proposition 9.16(iii) for a deterministic horizon, Steps 1 to 3).

The random number of arrivals (Step 6), the expected completion (Step 5) and the assembly over the
strips of the unit square (Section 9.8, Lemma 9.17) are WP-U6d's part.

Coordinates: the middle strip occupies `ℝ × [0, h)`, its vertex `j` is `iPoint ω.1 j` (vertex `0`
at `x = 0` is a virtual point, vertices `1, 2, ...` are the Poisson points); the neighbour below
(direction `-1`) is moved to `ℝ × [-h, 0)`, the neighbour above (direction `+1`) to
`ℝ × [h, 2h)` (`nbrPt`). For strip `s` of `M` strips of the unit square these are the
coordinates of `M h` times the unit square, shifted down by `s h`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6s

noncomputable section

open BHHBounds (Pt euclidDist)
open WP_U6a (iStrip iPoint)

/-- A sample of an infinite renewal strip: the gaps `p.1 l` (between the vertices `l` and
`l + 1`) and the heights `p.2 j` (Lemma 9.2 `ub:lem:strip`). -/
abbrev StripSample := (ℕ → ℝ) × (ℕ → ℝ)

/-- A sample of a strip and its two neighbouring strips: `ω.1` is the strip itself, `ω.2.1` the
neighbour below (direction `-1`), `ω.2.2` the neighbour above (direction `+1`). -/
abbrev Tri := StripSample × StripSample × StripSample

/-- The law of three independent infinite renewal strips (the restriction theorem used at the
start of Section 9.6: the processes in disjoint strips are independent). -/
def triStrip (G : StripGrid) : Measure Tri := (iStrip G).prod ((iStrip G).prod (iStrip G))

instance isProbabilityMeasure_triStrip (G : StripGrid) : IsProbabilityMeasure (triStrip G) := by
  unfold triStrip
  infer_instance

/-- The vertex `j` of the neighbour in direction `up` (`true` for `+1`, `false` for `-1`) in
the coordinates of the middle strip: the neighbour below lies in `ℝ × [-h, 0)`, the neighbour
above in `ℝ × [h, 2h)`. A target `z(u)` of Proposition 9.16(ii) is such a point. -/
def nbrPt (G : StripGrid) (ω : Tri) (up : Bool) (j : ℕ) : Pt :=
  if up then ((iPoint ω.2.2 j).1, G.h + (iPoint ω.2.2 j).2)
  else ((iPoint ω.2.1 j).1, (iPoint ω.2.1 j).2 - G.h)

/-- Positive gaps and heights in `[0, h)`: the range of almost every sample of an infinite
strip (`ae_stripGood`). -/
def StripGood (G : StripGrid) (p : StripSample) : Prop :=
  (∀ l, 0 < p.1 l) ∧ ∀ j, p.2 j ∈ Ico 0 G.h

/-- All three strips of `ω` are good (`ae_triGood`). -/
def TriGood (G : StripGrid) (ω : Tri) : Prop :=
  StripGood G ω.1 ∧ StripGood G ω.2.1 ∧ StripGood G ω.2.2

/-- Almost every sample of an infinite strip has positive gaps and heights in `[0, h)`. -/
theorem ae_stripGood (G : StripGrid) : ∀ᵐ p ∂(iStrip G), StripGood G p :=
  WP_U6c.ae_iStrip_good G

/-- Almost every sample of three strips is good. -/
theorem ae_triGood (G : StripGrid) : ∀ᵐ ω ∂(triStrip G), TriGood G ω := by
  have h := ae_stripGood G
  have h2 : ∀ᵐ z ∂((iStrip G).prod (iStrip G)), StripGood G z.1 ∧ StripGood G z.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
      Measure.quasiMeasurePreserving_snd.ae h] with z h1 h2
    exact ⟨h1, h2⟩
  unfold triStrip
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h,
    Measure.quasiMeasurePreserving_snd.ae h2] with ω h1 h3
  exact ⟨h1, h3⟩

/-- A path with spurs through the vertices `0, ..., K` of the middle strip of `ω`
(Proposition 9.16(i), (ii)): the vertices are split into the path `P` and the spurred vertices
`Sp`; `P` starts at the vertex `0` and ends at one of the last `w` vertices; the target of a
spurred vertex `u` is the vertex `(tgt u).2` of the neighbour in direction `(tgt u).1`, whose
first coordinate is larger than that of `u` and at most that of the vertex `K`; and the length of
`P` plus twice the lengths of the doubled edges `{u, z(u)}` is at most `B`. -/
def SpurPath (G : StripGrid) (w : ℕ) (ω : Tri) (K : ℕ) (P Sp : List ℕ) (tgt : ℕ → Bool × ℕ)
    (B : ℝ) : Prop :=
  ∃ hne : P ≠ [], (P ++ Sp).Perm (List.range (K + 1)) ∧ P.head hne = 0 ∧
    K + 1 - w ≤ P.getLast hne ∧
    (∀ u ∈ Sp, (iPoint ω.1 u).1 < (nbrPt G ω (tgt u).1 (tgt u).2).1 ∧
      (nbrPt G ω (tgt u).1 (tgt u).2).1 ≤ (iPoint ω.1 K).1) ∧
    BHHBounds.Upper.listPathLen (P.map (iPoint ω.1)) +
        2 * (Sp.map fun u => euclidDist (iPoint ω.1 u) (nbrPt G ω (tgt u).1 (tgt u).2)).sum ≤
      B

/-- The conclusion of Proposition 9.16 with spurs for a deterministic horizon (the data that
`stripSpur_bound` provides; field names follow the proof of the proposition).

* `len ω n`: the cost of the arrival step `n` of the rule with spurs on `ω` (the lengths of the
  edges added when the vertex `w + n` arrives, plus `2 |u - z(u)|` if the designated vertex `u`
  is spurred at this step, the variable `ℓ` of the proof); measurable and nonnegative.
* `len_le`: for a good sample, the cost of step `n` is at most `L (X_{w+n} + h)`, where
  `X_{w+n}` is the first coordinate of the newest vertex (the bound of Step 6).
* `path`: for a good sample and every `K`, a path with spurs through the vertices `0, ..., K`
  whose length plus twice the doubled edges is at most the cost of the first `K + 1 - w` steps
  plus `(w - 1) (X_K - X_{K+1-w} + h)` for the completion edges (Steps 4 and 5). For
  `K + 1 < w` no step is made, and the path visits the vertices in their order.
* `lintegral_len_le`: the expected cost of the first `m` steps is at most `m g + C`
  (Steps 1 to 3). -/
structure StripSpurBound (Q : SpurProblem) (g : ℝ) where
  /-- The constant of the expected cost (for example `2 ∑ |V|`). -/
  C : ℝ
  /-- The constant of the pointwise bound of one step. -/
  L : ℝ
  C_nonneg : 0 ≤ C
  L_nonneg : 0 ≤ L
  /-- The cost of the arrival step `n`. -/
  len : Tri → ℕ → ℝ
  measurable_len : ∀ n, Measurable fun ω => len ω n
  len_nonneg : ∀ ω n, 0 ≤ len ω n
  len_le : ∀ ω, TriGood Q.G ω → ∀ n, len ω n ≤ L * ((iPoint ω.1 (Q.w + n)).1 + Q.G.h)
  path : ∀ ω, TriGood Q.G ω → ∀ K : ℕ, ∃ (P Sp : List ℕ) (tgt : ℕ → Bool × ℕ),
    SpurPath Q.G Q.w ω K P Sp tgt (∑ n ∈ range (K + 1 - Q.w), len ω n +
      ((Q.w : ℝ) - 1) * ((iPoint ω.1 K).1 - (iPoint ω.1 (K + 1 - Q.w)).1 + Q.G.h))
  lintegral_len_le : ∀ m : ℕ,
    ∫⁻ ω, ENNReal.ofReal (∑ n ∈ range m, len ω n) ∂(triStrip Q.G) ≤ ENNReal.ofReal (m * g + C)

/-- **Proposition 9.16 with spurs** (`ub:prop:spurstrip`, paper:3651-3663) for a deterministic
horizon, in the renewal model of a strip with two independent infinite neighbours: under the
certificate (9.3) of `expectedTourLength_div_sqrt_le_of_cert` (Theorem 9.11), the rule with spurs
of the minimising threshold indices and choices (Definition 9.15, WP-U6a's `spurStep`) has the
properties of `StripSpurBound`. -/
theorem stripSpur_bound (Q : SpurProblem) (hcost : IsEdgeBound Q.G Q.cost) (V : Q.State → ℝ)
    (g : ℝ) (hcert : ∀ s, Q.certOp V s ≤ V s + g) : Nonempty (StripSpurBound Q g) := by
  refine ⟨{ C := 2 * ∑ s, |V s|
            L := (WP_U6c.maxEdges Q : ℝ) + 4
            C_nonneg := by positivity
            L_nonneg := by positivity
            len := fun ω n => WP_U6c.lenR Q V ω.1 ω.2.1 ω.2.2 n
            measurable_len := fun n => WP_U6c.measurable_lenR Q V n
            len_nonneg := fun ω n => WP_U6c.lenStep_nonneg Q V _ _ _ _ _ _
            len_le := fun ω hω n => WP_U6c.lenR_le Q V ω.1 ω.2.1 ω.2.2 hω.1.1 hω.1.2 n
            path := fun ω hω K => ?_
            lintegral_len_le := fun m => WP_U6c.lintegral_lenR_le Q V hcost hcert m }⟩
  obtain ⟨P, Sp, tgt, h⟩ := WP_U6c.path_lenR Q V ω.1 ω.2.1 ω.2.2 hω.1.1 hω.1.2 K
  exact ⟨P, Sp, tgt, h⟩

end

end TSPConstant.WP_U6s
