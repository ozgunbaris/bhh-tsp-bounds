/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Pair

/-!
# The gap term of phase 2: the data of the verified sum (Theorem 3.10 with Theorem O9)

Frozen definitions of phase 2 (`lean_lower2/PLAN.md` Section 3.2): the exact value `cellVal κ c t C`
of a cell `C` of the configurations of the three nearest points of the Palm point `o` at a level
`t`, and the data `GapData2 κ c` of the verified sum, whose value is
`∑_j (t_j - t_{j-1}) ∑_k max (L_k, 0)` with `L_k ≤ cellVal κ c t_j C_k`. Sources: Sections 3.2 to 3.4,
3.10 and 4.12 of `paper/proof_note_lower_06690_v2.md`, DESIGN Section 2 (`gap2/design/DESIGN.md`).

Notation (proof note Section 3.2). `p₁, p₂, p₃` are the three nearest points of `o`,
`r_i = |p_i|`, `r₁ < r₂ < r₃`, `O` the closed disc `B(o, r₃)`; `w_i = (r_i - c - t)/κ - r₃`,
`B_i = B(p_i, w_i)` (closed), `E_i = {d₃(p_i) ≤ w_i}` (`p_i` good). For a far point `x`, `|x| > r₃`:
`g = (|x| - c - t)/κ - r₃`, `X = B(x, g)`, and `x` is bad (gap to `o` below `t`) exactly when `X`
holds at most two points other than `x`. Given `F = (p₁, p₂, p₃)` the other points of the Palm
process form a Poisson process of intensity 1 on `{|y| > r₃}` (Lemma 3.3), so every conditional
probability below is the probability of an event of the independent Poisson counts of the Venn
atoms outside `O` (`atomProb`); the points `o, p₁, p₂, p₃` (and `x`) are counted by `known`.

* `pE23 κ c t p₁ p₂ p₃ = P(E₂ E₃ | F)`, `pE123 … = P(E₁ E₂ E₃ | F)`,
  `pBad23 … x = P(x bad, E₂, E₃ | F, x)` (with `x` added);
* `farTerm … = ∫_{|x| > r₃} P(x bad, E₂, E₃ | F, x) dx = E[N_far 1{E₂ E₃} | F]` (Lemma 3.3);
* coordinates `(r₃, s, φ)`: `p₃ = (r₃, 0)`, `p₂ = (r₃ - s)(cos φ, sin φ)`; `rho r₃ s φ` is the density
  `4π² r₃ r₂³ e^{-π r₃²}` of `(r₃, s, φ)` on `0 < s < r₃`, `0 < φ < π` (Lemma 3.3), and `p₁` is
  uniform on the open disc of radius `r₂ = r₃ - s` given `(p₂, p₃)` (`p1Avg`);
* `cellVal κ c t C = (1/2) ∫_C rho · E_{p₁}[P(E₂E₃|F) + P(E₁E₂E₃|F) - farTerm]`, which is
  `E°[1_C 1{E₂E₃} (1 - N_t/2)]` by Lemma 3.2 (`N_t = 1{p₁ bad} + N_far` on `E₂E₃`).

`GapData2` records levels `0 < t₀ < t₁ < …` and, for each level, a list of measurable cells in
`(r₃, s, φ)` that are pairwise disjoint up to null sets, each with a number `L ≤ cellVal`. Lemma 3.1(b)
(levels), Lemma 3.2 with the selection `{k : L_k > 0}` and the disjointness give
`(1/2) E°[A(o)] ≥ GapData2.value`; the term theorem `le_liminf_gapSum2` (labels G1 to G15) states it
for the sample sums. The overlap correction of Section 4 needs no field of its own: Theorem O9 bounds
the same `cellVal` from below by `L_k + Δ_k`, which the checker of the gap term stores as `L`.

`cellVal` is defined with Bochner integrals; the integrands are measurable and bounded on bounded
sets of `(r₃, s, φ)` and `rho` decays like `e^{-π r₃²}`, which the proofs of G14 and G15 must show
(a non-integrable integrand would give the integral the value `0`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- `|p|`, the distance from the origin. -/
def nrm (p : Pt) : ℝ := euclidDist p (0, 0)

/-- The index set of the Venn atoms of `m` sets: the nonempty subsets of `Fin m`. -/
abbrev AtomIdx (m : ℕ) := {I : Finset (Fin m) // I.Nonempty}

/-- The Venn atom of the sets `S j` with index set `I`, outside `O`: the points outside `O` that lie
in `S j` exactly for `j ∈ I`. -/
def vennAtom {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (I : Finset (Fin m)) : Set Pt :=
  {q | q ∉ O ∧ ∀ j, q ∈ S j ↔ j ∈ I}

/-- The law of independent Poisson counts of the Venn atoms outside `O`, with the atom areas as
means. -/
def atomLaw {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) : Measure (AtomIdx m → ℕ) :=
  Measure.pi fun I => ProbabilityTheory.poissonMeasure (area (vennAtom S O I.1)).toNNReal

/-- The number of points in `S j \ O` from the counts `k` of the atoms. -/
def setCount {m : ℕ} (k : AtomIdx m → ℕ) (j : Fin m) : ℕ :=
  ∑ I ∈ Finset.univ.filter (fun I : AtomIdx m => j ∈ I.1), k I

/-- The probability that the numbers of Poisson points in the sets `S j \ O` satisfy `E`. -/
def atomProb {m : ℕ} (S : Fin m → Set Pt) (O : Set Pt) (E : (Fin m → ℕ) → Prop) : ℝ :=
  (atomLaw S O {k | E (setCount k)}).toReal

open Classical in
/-- The number of the listed points in `A`. -/
def known (L : List Pt) (A : Set Pt) : ℕ := (L.filter fun q => decide (q ∈ A)).length

/-- The radius `(r - c - t)/κ - r₃` of the good-point disc of a point at distance `r` from `o`. -/
def wR (κ c t r r3 : ℝ) : ℝ := (r - c - t) / κ - r3

/-- `P(E₂ E₃ | F)`: `B₂` holds at least three points other than `p₂` (the known ones among
`o, p₁, p₃`), and `B₃` at least three other than `p₃`. -/
def pE23 (κ c t : ℝ) (p1 p2 p3 : Pt) : ℝ :=
  let r3 := nrm p3
  let B2 := cdisk p2 (wR κ c t (nrm p2) r3)
  let B3 := cdisk p3 (wR κ c t r3 r3)
  atomProb ![B2, B3] (cdisk (0, 0) r3) fun N =>
    3 ≤ N 0 + known [(0, 0), p1, p3] B2 ∧ 3 ≤ N 1 + known [(0, 0), p1, p2] B3

/-- `P(E₁ E₂ E₃ | F)`. -/
def pE123 (κ c t : ℝ) (p1 p2 p3 : Pt) : ℝ :=
  let r3 := nrm p3
  let B1 := cdisk p1 (wR κ c t (nrm p1) r3)
  let B2 := cdisk p2 (wR κ c t (nrm p2) r3)
  let B3 := cdisk p3 (wR κ c t r3 r3)
  atomProb ![B1, B2, B3] (cdisk (0, 0) r3) fun N =>
    3 ≤ N 0 + known [(0, 0), p2, p3] B1 ∧ 3 ≤ N 1 + known [(0, 0), p1, p3] B2 ∧
      3 ≤ N 2 + known [(0, 0), p1, p2] B3

/-- `P(x bad, E₂, E₃ | F, x)` for a far point `x` (with `x` added to the configuration): `X` holds
at most two points other than `x`, and `E₂`, `E₃` hold with `x` counted where it lies in `B₂`,
`B₃`. -/
def pBad23 (κ c t : ℝ) (p1 p2 p3 x : Pt) : ℝ :=
  let r3 := nrm p3
  let X := cdisk x (wR κ c t (nrm x) r3)
  let B2 := cdisk p2 (wR κ c t (nrm p2) r3)
  let B3 := cdisk p3 (wR κ c t r3 r3)
  atomProb ![X, B2, B3] (cdisk (0, 0) r3) fun N =>
    N 0 + known [(0, 0), p1, p2, p3] X ≤ 2 ∧ 3 ≤ N 1 + known [(0, 0), p1, p3, x] B2 ∧
      3 ≤ N 2 + known [(0, 0), p1, p2, x] B3

/-- `E[N_far 1{E₂ E₃} | F] = ∫_{|x| > r₃} P(x bad, E₂, E₃ | F, x) dx` (Lemma 3.3). -/
def farTerm (κ c t : ℝ) (p1 p2 p3 : Pt) : ℝ :=
  ∫ x in {x : Pt | nrm p3 < nrm x}, pBad23 κ c t p1 p2 p3 x

/-- The mean of `h p₁` for `p₁` uniform on the open disc of radius `r₂` about `o`. -/
def p1Avg (r2 : ℝ) (h : Pt → ℝ) : ℝ :=
  (Real.pi * r2 ^ 2)⁻¹ * ∫ p1 in {q : Pt | nrm q < r2}, h p1

/-- `p₂ = (r₃ - s)(cos φ, sin φ)`. -/
def pt2 (r3 s φ : ℝ) : Pt := ((r3 - s) * Real.cos φ, (r3 - s) * Real.sin φ)

/-- `p₃ = (r₃, 0)`. -/
def pt3 (r3 : ℝ) : Pt := (r3, 0)

/-- The density `ρ = 4π² r₃ r₂³ e^{-π r₃²}` of `(r₃, s, φ)`, `r₂ = r₃ - s`, on `0 < s < r₃`,
`0 < φ < π` (Lemma 3.3: Mecke formula with `k = 3`, `p₁` integrated out, rotation and reflection
removed). -/
def rho (r3 s φ : ℝ) : ℝ :=
  if 0 < s ∧ s < r3 ∧ 0 < φ ∧ φ < Real.pi then
    4 * Real.pi ^ 2 * r3 * (r3 - s) ^ 3 * Real.exp (-(Real.pi * r3 ^ 2))
  else 0

/-- The integrand of `cellVal` at `q = (r₃, s, φ)`. -/
def cellIntegrand (κ c t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  rho q.1 q.2.1 q.2.2 * p1Avg (q.1 - q.2.1) fun p1 =>
    pE23 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) + pE123 κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1) -
      farTerm κ c t p1 (pt2 q.1 q.2.1 q.2.2) (pt3 q.1)

end Gap2

open Gap2

/-- **The exact value of a cell** at the level `t`: `E°[1_C 1{E₂E₃} (1 - N_t/2)]`, by Lemma 3.2 of
the proof note, for a set `C` of `(r₃, s, φ)`. -/
def cellVal (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) : ℝ :=
  (1 / 2) * ∫ q in C, cellIntegrand κ c t q

/-- One cell of the verified sum at the level `t`: a measurable set of `(r₃, s, φ)` with a lower
bound `L` of its exact value (Proposition 3.9, or Theorem O9 with the overlap correction). -/
structure GapEntry2 (κ c t : ℝ) where
  C : Set (ℝ × ℝ × ℝ)
  L : ℝ
  meas : MeasurableSet C
  L_le : L ≤ cellVal κ c t C

/-- The data of the verified sum of the gap term (Theorem 3.10 with Theorem O9): levels
`0 < t 0 < t 1 < …` and, at each level, cells that are pairwise disjoint up to null sets. -/
structure GapData2 (κ c : ℝ) where
  nlev : ℕ
  t : Fin nlev → ℝ
  t_pos : ∀ j, 0 < t j
  t_mono : StrictMono t
  cells : (j : Fin nlev) → List (GapEntry2 κ c (t j))
  disj : ∀ j, (cells j).Pairwise fun E E' => AEDisjoint volume E.C E'.C

/-- `∑_j (t_j - t_{j-1}) ∑_k max (L_k, 0)` with `t_{-1} = 0` (Theorem 3.10). -/
def GapData2.value {κ c : ℝ} (A : GapData2 κ c) : ℝ :=
  ∑ j : Fin A.nlev, (A.t j - (if h : (j : ℕ) = 0 then 0 else A.t ⟨j - 1, by omega⟩)) *
    ((A.cells j).map fun E => max E.L 0).sum

/-- The data with no level: value `0` (used by the CI instance of `TSPMainSmallL2`). -/
def GapData2.empty (κ c : ℝ) : GapData2 κ c where
  nlev := 0
  t := Fin.elim0
  t_pos := fun j => j.elim0
  t_mono := fun j => j.elim0
  cells := fun j => j.elim0
  disj := fun j => j.elim0

theorem GapData2.value_empty (κ c : ℝ) : (GapData2.empty κ c).value = 0 :=
  Finset.sum_eq_zero fun j _ => Fin.elim0 j

end

end TSPConstantL2
