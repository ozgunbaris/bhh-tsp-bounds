/-
Lookahead package (task B1, 16 December 2026): the statements of Theorem Y1
(`explore3/P1_lookahead/theorem/THEOREM_Y1_v2.md`, Sections 1, 2 and 7.1).

* `RevGrids`: the revelation schedule of Definition 1, one phase-1 `StripGrid` per age (heights at
  the ages `-Ly, …, w` read `t` and `Ny`, gaps at the ages `-Lg, …, w - 1` read `q` and `Ng`), all
  with the same `h`, and the refinement condition (R1).
* `RevGrids.Config` (cell configuration of Definition 2), `DConf` (decision configuration of
  Definition 3), `compat` (`κ ∈ K(c)`), `revW` (`π(κ | c)`), `shift` (`sh`).
* `RevSpurParams`: designated index, extension number, bands `[0, b₋)` and `[h - b₊, h)` that are
  unions of cells of the age-`d` heights, thresholds; `dirY`, `extY`, `rowY`, `pieceAreaY`, `RJY`,
  `ThetaJY` (Definition 4 with the decision-time cells: means and variances of the gap cells, the
  lower end of the gap cell as the width of a piece, midpoint and variance of the height cell).
* `RevProblem`, `choiceCostY`, `bestValueY`, `termY`, `certOpY` (the left side of (Y1) minimised over
  the rule), `IsCellEdgeBound` (condition (E) of Definition 5 for every edge and decision
  configuration).
* `RevProblem.TheoremY1`: the conclusion (b) of Theorem Y1 as a proposition about a problem. It is
  proved for every problem in `Y1/MainY.lean` (`RevProblem.theoremY1`, task B4).

Index conventions. Height cells of a decision configuration are indexed by `i : Fin (w + Ly + 1)`,
age `i - Ly`; present vertex `k ≤ w` (age `k`) has the index `Ly + k`. Gap cells are indexed by
`i : Fin (w + Lg)`, age `i - Lg`; the gap `γ_k` between present vertices `k + 1` and `k` has the
index `Lg + k`. A cell configuration holds position `p` (`1 - Ly ≤ p ≤ w` for heights,
`1 - Lg ≤ p ≤ w - 1` for gaps) at the index `p - 1 + Ly` (resp. `p - 1 + Lg`), with the cell of
age `p - 1`, so the shift keeps the index and drops the last one.
-/
import Mathlib
import TSPConstant.Upper.Statements
import TSPConstant.OKeefe.Asymptotics

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

/-! ## Revelation schedules -/

/-- **Per-age partitions** (Definition 1). -/
structure RevGrids where
  h : ℝ
  h_pos : 0 < h
  w : ℕ
  w_pos : 1 ≤ w
  Ly : ℕ
  Lg : ℕ
  Gy : Fin (w + Ly + 1) → StripGrid
  Gg : Fin (w + Lg) → StripGrid
  hy : ∀ i, (Gy i).h = h
  hg : ∀ i, (Gg i).h = h
  /-- (R1) for the heights: every cell of age `a + 1` lies in one cell of age `a`. -/
  refY : ∀ (i : Fin (w + Ly)) (b' : Fin (Gy i.succ).Ny), ∃ b : Fin (Gy i.castSucc).Ny,
    (Gy i.succ).heightSet b' ⊆ (Gy i.castSucc).heightSet b
  /-- (R1) for the gaps. -/
  refG : ∀ (i : ℕ) (hi : i + 1 < w + Lg) (a' : Fin (Gg ⟨i + 1, hi⟩).Ng),
    ∃ a : Fin (Gg ⟨i, by omega⟩).Ng, (Gg ⟨i + 1, hi⟩).gapSet a' ⊆ (Gg ⟨i, by omega⟩).gapSet a

namespace RevGrids

variable (R : RevGrids)

theorem le_gap : R.w - 1 + R.Lg ≤ R.w + R.Lg := by omega

/-- The cell configuration of a decision state (Definition 2). -/
abbrev Config :=
  ((i : Fin (R.w + R.Ly)) → Fin (R.Gy i.castSucc).Ny) ×
    ((i : Fin (R.w - 1 + R.Lg)) → Fin (R.Gg (Fin.castLE R.le_gap i)).Ng)

/-- A decision configuration (Definition 3). -/
abbrev DConf := ((i : Fin (R.w + R.Ly + 1)) → Fin (R.Gy i).Ny) × ((i : Fin (R.w + R.Lg)) → Fin (R.Gg i).Ng)

/-- The index of the gap position that follows the state index `i` in a decision configuration. -/
def gNext (i : Fin (R.w - 1 + R.Lg)) : Fin (R.w + R.Lg) :=
  ⟨i.val + 1, by have := i.isLt; have := R.w_pos; omega⟩

/-- The index of the fresh gap position (age `-Lg`). -/
def g0 : Fin (R.w + R.Lg) := ⟨0, by have := R.w_pos; omega⟩

/-- `κ ∈ K(c)`: every cell of `κ` at a position that `c` holds lies in the cell of `c`. -/
def compat (c : R.Config) (κ : R.DConf) : Prop :=
  (∀ i : Fin (R.w + R.Ly), (R.Gy i.succ).heightSet (κ.1 i.succ) ⊆ (R.Gy i.castSucc).heightSet (c.1 i)) ∧
  (∀ i : Fin (R.w - 1 + R.Lg),
    (R.Gg (R.gNext i)).gapSet (κ.2 (R.gNext i)) ⊆ (R.Gg (Fin.castLE R.le_gap i)).gapSet (c.2 i))

/-- The revelation weight `π(κ | c)` (Definition 3). -/
def revW (c : R.Config) (κ : R.DConf) : ℝ := by
  classical
  exact if R.compat c κ then
    ((R.Gy 0).pHeight (κ.1 0) *
      ∏ i : Fin (R.w + R.Ly), (R.Gy i.succ).pHeight (κ.1 i.succ) / (R.Gy i.castSucc).pHeight (c.1 i)) *
    ((R.Gg R.g0).pGap (κ.2 R.g0) *
      ∏ i : Fin (R.w - 1 + R.Lg),
        (R.Gg (R.gNext i)).pGap (κ.2 (R.gNext i)) / (R.Gg (Fin.castLE R.le_gap i)).pGap (c.2 i))
  else 0

/-- The shift `sh(κ)`: the cell configuration after the decision. -/
def shift (κ : R.DConf) : R.Config := (fun i => κ.1 i.castSucc, fun i => κ.2 (Fin.castLE R.le_gap i))

/-- The index of the height cell of present vertex `k` (age `k`). -/
def yIdx (k : ℕ) (hk : k ≤ R.w) : Fin (R.w + R.Ly + 1) := ⟨R.Ly + k, by omega⟩

/-- The index of the gap cell of age `k` (the gap `γ_k`). -/
def gIdx (k : ℕ) (hk : k < R.w) : Fin (R.w + R.Lg) := ⟨R.Lg + k, by omega⟩

/-- The mean of the gap cell of age `k < w` of `κ` (its class law in the grid of that age). -/
def gMean (κ : R.DConf) (k : ℕ) (hk : k < R.w) : ℝ := (R.Gg (R.gIdx k hk)).classMean (κ.2 (R.gIdx k hk))

/-- The variance of the gap cell of age `k < w` of `κ`. -/
def gVar (κ : R.DConf) (k : ℕ) (hk : k < R.w) : ℝ := (R.Gg (R.gIdx k hk)).classVar (κ.2 (R.gIdx k hk))

/-- The lower end of the gap cell of age `k < w` of `κ` (the width of a piece). -/
def gLo (κ : R.DConf) (k : ℕ) (hk : k < R.w) : ℝ := (R.Gg (R.gIdx k hk)).q (κ.2 (R.gIdx k hk))

end RevGrids

/-! ## Spur parameters and rows with decision-time cells -/

/-- Designated index `d`, extension number `E < d`, the bands `[0, bLo)` and `[h - bHi, h)` (each a
union of cells of the age-`d` heights), thresholds `θ 1 < … < θ Nθ`. -/
structure RevSpurParams (R : RevGrids) where
  d : ℕ
  d_pos : 1 ≤ d
  d_le : d ≤ R.w
  E : ℕ
  E_lt : E < d
  bLo : ℝ
  bHi : ℝ
  bLo_nonneg : 0 ≤ bLo
  bHi_nonneg : 0 ≤ bHi
  b_le : bLo + bHi ≤ R.h
  bands_cells : ∀ b : Fin (R.Gy (R.yIdx d d_le)).Ny,
    ((R.Gy (R.yIdx d d_le)).heightSet b ⊆ Ico 0 bLo ∨
      Disjoint ((R.Gy (R.yIdx d d_le)).heightSet b) (Ico 0 bLo)) ∧
    ((R.Gy (R.yIdx d d_le)).heightSet b ⊆ Ico (R.h - bHi) R.h ∨
      Disjoint ((R.Gy (R.yIdx d d_le)).heightSet b) (Ico (R.h - bHi) R.h))
  Nθ : ℕ
  θ : ℕ → ℝ
  θ_pos : 0 < θ 1
  θ_strictMono : StrictMonoOn θ (Icc 1 Nθ)

namespace RevSpurParams

variable {R : RevGrids} (P : RevSpurParams R)

/-- The band of the direction `δ` (`-1`: `[0, bLo)`, otherwise `[h - bHi, h)`). -/
def band (δ : ℤ) : Set ℝ := if δ = -1 then Ico 0 P.bLo else Ico (R.h - P.bHi) R.h

/-- The height cell of the designated point at the decision (age `d`). -/
def dCell (κ : R.DConf) : Set ℝ := (R.Gy (R.yIdx P.d P.d_le)).heightSet (κ.1 (R.yIdx P.d P.d_le))

/-- `dir(κ^y_d)`. -/
def dirY (κ : R.DConf) : ℤ := by
  classical
  exact if P.dCell κ ⊆ Ico 0 P.bLo then -1 else if P.dCell κ ⊆ Ico (R.h - P.bHi) R.h then 1 else 0

/-- The extension `e`: the largest `e ≤ E` such that the cells of the heights of ages
`d - 1, …, d - e` do not meet the band of the designated point. -/
def extY (κ : R.DConf) : ℕ := by
  classical
  exact ((Finset.range (P.E + 1)).filter fun e => ∀ i ∈ Finset.Icc 1 e,
    Disjoint ((R.Gy (R.yIdx (P.d - i) (by have := P.d_le; omega))).heightSet
      (κ.1 (R.yIdx (P.d - i) (by have := P.d_le; omega)))) (P.band (P.dirY κ))).sup id

/-- The row of a decision configuration: `none` when the designated point has no direction, else
its direction and extension. -/
def rowY (κ : R.DConf) : Option (ℤ × ℕ) := if P.dirY κ = 0 then none else some (P.dirY κ, P.extY κ)

/-- `area {ζ ∈ D(ω_p) : ψ_p(ζ) ≤ θ}` of Definition 4 for the piece `p ≤ e` of the row with
direction `δ`: `M_p`, `V_p` the sums of the means and variances of the gap cells of ages
`d - 1, …, d - p`, `ω_p` the lower end of the gap cell of age `d - 1 - p`, `o` the distance of the
midpoint of the designated height cell from the side of `δ`, `τ²` the variance of that cell. -/
def pieceAreaY (κ : R.DConf) (δ : ℤ) (p : ℕ) (hp : p < P.d) (θ : ℝ) : ℝ :=
  let Gd := R.Gy (R.yIdx P.d P.d_le)
  let yd := κ.1 (R.yIdx P.d P.d_le)
  let mp : ℝ := ∑ i : Fin p, R.gMean κ (P.d - 1 - i) (by have := P.d_le; have := i.isLt; omega)
  let vp : ℝ := ∑ i : Fin p, R.gVar κ (P.d - 1 - i) (by have := P.d_le; have := i.isLt; omega)
  let o : ℝ := if δ = -1 then Gd.hMid yd else R.h - Gd.hMid yd
  (volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 (R.gLo κ (P.d - 1 - p) (by have := P.d_le; omega)) ∧
      z.2 ∈ Icc 0 R.h ∧ 2 * Real.sqrt ((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + Gd.hClassVar yd) ≤ θ}).toReal

/-- `R_J` of Definition 4 for the row of `κ`; `0` without a row and for `J = 0`. -/
def RJY (κ : R.DConf) (J : ℕ) : ℝ :=
  match P.rowY κ with
  | none => 0
  | some (δ, e) =>
    if J = 0 then 0 else
      1 - Real.exp (-(∑ p ∈ Finset.range (min e P.E + 1),
        if hp : p < P.d then P.pieceAreaY κ δ p hp (P.θ J) else 0))

/-- `Θ_J` of Definition 4. -/
def ThetaJY (κ : R.DConf) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 J, (P.RJY κ j - P.RJY κ (j - 1)) * P.θ j

end RevSpurParams

/-! ## The certificate operator -/

/-- **A problem of Theorem Y1**: the schedule, the frontier automaton, the spur parameters with the
soundness of the automaton for the designated index, and the cost table `Ξ`, given for every edge
and decision configuration (Definition 5 reads only the cells of the edge). -/
structure RevProblem where
  R : RevGrids
  A : FrontierAutomaton R.w
  P : RevSpurParams R
  sound : A.Sound P.d
  cost : Edge R.w → R.DConf → ℝ

namespace RevProblem

variable (Q : RevProblem)

/-- A decision state `(f, c)`. -/
abbrev State := Q.A.F × Q.R.Config

/-- `c̄(κ, σ)`. -/
def choiceCostY (κ : Q.R.DConf) (ch : List (Edge Q.R.w)) : ℝ := (ch.map fun e => Q.cost e κ).sum

/-- `min` over the allowed choices of `f` of `c̄(κ, σ) + V(f(σ), sh κ)`. -/
def bestValueY (V : Q.State → ℝ) (f : Q.A.F) (κ : Q.R.DConf) : ℝ :=
  SpurProblem.listMin (fun p : List (Edge Q.R.w) × Q.A.F => Q.choiceCostY κ p.1 + V (p.2, Q.R.shift κ))
    (Q.A.trans f) (Q.A.trans_ne f)

/-- The bracket of (Y1) for the decision configuration `κ`, minimised over the threshold index and
the two choices. -/
def termY (V : Q.State → ℝ) (s : Q.State) (κ : Q.R.DConf) : ℝ :=
  match Q.A.spurTo s.1, Q.P.rowY κ with
  | some f', some _ =>
      (Finset.range (Q.P.Nθ + 1)).inf' ⟨0, by simp⟩ fun J =>
        (1 - Q.P.RJY κ J) * Q.bestValueY V s.1 κ + Q.P.RJY κ J * Q.bestValueY V f' κ +
          Q.P.ThetaJY κ J
  | _, _ => Q.bestValueY V s.1 κ

/-- **The left side of (Y1)**, minimised over the rule: `Σ_κ π(κ | c) [ … ]`. -/
def certOpY (V : Q.State → ℝ) (s : Q.State) : ℝ := ∑ κ : Q.R.DConf, Q.R.revW s.2 κ * Q.termY V s κ

/-- **Condition (E)** of Definition 5 for every edge and decision configuration: under the product
of the cell laws of the gaps and of the two heights of the edge, the expected length of the edge is
at most its cost. -/
def IsCellEdgeBound : Prop :=
  ∀ (e : Edge Q.R.w) (κ : Q.R.DConf),
    ∫⁻ x : (Fin (e.1.2.val - e.1.1.val) → ℝ) × (ℝ × ℝ),
        ENNReal.ofReal (Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2))
      ∂((Measure.pi fun l : Fin (e.1.2.val - e.1.1.val) =>
            (Q.R.Gg (Q.R.gIdx (e.1.1.val + l) (by have := l.isLt; have := e.1.2.isLt; omega))).gapClassLaw
              (κ.2 (Q.R.gIdx (e.1.1.val + l) (by have := l.isLt; have := e.1.2.isLt; omega)))).prod
          (((Q.R.Gy (Q.R.yIdx e.1.1.val (by have := e.1.1.isLt; omega))).heightClassLaw
              (κ.1 (Q.R.yIdx e.1.1.val (by have := e.1.1.isLt; omega)))).prod
            ((Q.R.Gy (Q.R.yIdx e.1.2.val (by have := e.1.2.isLt; omega))).heightClassLaw
              (κ.1 (Q.R.yIdx e.1.2.val (by have := e.1.2.isLt; omega)))))) ≤
      ENNReal.ofReal (Q.cost e κ)

/-- **Theorem Y1 (b)** as a proposition about a problem: if the costs satisfy (E) and a table `V`
satisfies (Y1) with `g` at every decision state, then `E L_n / √n ≤ g + ε` for all large `n`.
`THEOREM_Y1_v2.md` Section 3 proves it on paper; `Y1/MainY.lean` proves it in Lean for every problem
(`RevProblem.theoremY1`). -/
def TheoremY1 : Prop :=
  Q.IsCellEdgeBound → ∀ (V : Q.State → ℝ) (g : ℝ), (∀ s, Q.certOpY V s ≤ V s + g) →
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, BHHBounds.expectedTourLength n / Real.sqrt n ≤ g + ε

/-- Theorem Y1 (b) for a problem for which `TheoremY1` holds. -/
theorem expectedTourLength_div_sqrt_le_of_certY (hY1 : Q.TheoremY1) (hcost : Q.IsCellEdgeBound)
    (V : Q.State → ℝ) (g : ℝ) (hcert : ∀ s, Q.certOpY V s ≤ V s + g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, BHHBounds.expectedTourLength n / Real.sqrt n ≤ g + ε :=
  hY1 hcost V g hcert

/-- Theorem Y1 (a): `β ≤ g` for every BHH constant. -/
theorem upper_of_tableY (hY1 : Q.TheoremY1) (hcost : Q.IsCellEdgeBound) (g : ℝ)
    (hV : ∃ V : Q.State → ℝ, ∀ s, Q.certOpY V s ≤ V s + g) (β : ℝ)
    (hβ : BHHBounds.IsBHHConstant β) : β ≤ g := by
  obtain ⟨V, hV⟩ := hV
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (Q.expectedTourLength_div_sqrt_le_of_certY hY1 hcost V g hV ε hε)

/-- Theorem Y1 (c): every limit of `E L_n / √n` is at most `g`. -/
theorem limit_le_of_tableY (hY1 : Q.TheoremY1) (hcost : Q.IsCellEdgeBound) (g : ℝ)
    (hV : ∃ V : Q.State → ℝ, ∀ s, Q.certOpY V s ≤ V s + g) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => BHHBounds.expectedTourLength n / Real.sqrt n) atTop (nhds L)) :
    L ≤ g := by
  obtain ⟨V, hV⟩ := hV
  exact le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto hL (Q.expectedTourLength_div_sqrt_le_of_certY hY1 hcost V g hV ε hε)

end RevProblem

end

end TSPConstant3
