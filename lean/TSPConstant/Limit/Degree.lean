/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Triangle

/-!
# Degree terms: the cells of `M̄`

Frozen definitions of the interface (BLUEPRINT.md Section 5.3, FX:30-123 replacing AP:762-854):
the disks of a cell of Proposition 8.32 (`prop:Mcells`, paper:2310-2383) with Lemmas 8.27 to 8.29,
the value `Ψ` of paper:2330-2333 and the sum (8.23) (paper:2334-2336).

The upper count limits `kUp` lie in `ℤ` with `-1 ≤ kUp j`: Proposition 8.32(iv) allows
`k̄_j = -1` (paper:2322-2323), and a negative limit admits no count vector, so the terms of the
sign patterns with `ε_j = 1` vanish, as "a term with a negative `k^ε_j` is `0`" (paper:2333);
BLUEPRINT.md Section 1.4, item 1. `MCell.adm` quantifies over the closed squares `csqr`, the
paper's closed `Z` (paper:2310), so that the reflection in the first axis maps cells to cells;
`region`, `μ1_le` and `μ2_le` keep the half-open `sqr`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-- The disks of a cell of Proposition 8.32: centres `a j` (with `a 2 = (1,0)`), lower radii
(`≤ 0` means no lower disk), upper radii and the count limits; `kUp j = -1` is allowed. -/
structure MDisks where
  a : Fin 3 → Pt
  rLow : Fin 3 → ℝ
  rUp : Fin 3 → ℝ
  kLow : Fin 3 → ℕ
  kUp : Fin 3 → ℤ

namespace MDisks

/-- The set `A^ε_j` (lower disk for `e j = false`, upper for `true`) outside `B(o, 1)`. -/
def set (D : MDisks) (e : Fin 3 → Bool) (j : Fin 3) : Set Pt :=
  (if e j then cdisk (D.a j) (D.rUp j) else cdisk (D.a j) (D.rLow j)) \ cdisk (0, 0) 1

/-- The count limit of site `j` for the sign pattern `e`, in `ℤ`. -/
def lim (D : MDisks) (e : Fin 3 → Bool) (j : Fin 3) : ℤ :=
  if e j then D.kUp j else (D.kLow j : ℤ)

/-- The Venn atom of the sets `A^ε_j` with index set `I` (Lemma 8.28). -/
def alpha (D : MDisks) (e : Fin 3 → Bool) (I : Finset (Fin 3)) : ℝ :=
  area {p | ∀ j, p ∈ D.set e j ↔ j ∈ I}

/-- The area of `B(o, 1)` together with the sets `A^ε_j`. -/
def Ueps (D : MDisks) (e : Fin 3 → Bool) : ℝ := area (cdisk (0, 0) 1 ∪ ⋃ j, D.set e j)

end MDisks

/-- `I_p(U, D_b) - I_p(U, D_{b-1})` with `I_p(U, ∞) = 0`. -/
def IpBin (p : ℕ) (U Dlo : ℝ) (Dhi : Option ℝ) : ℝ :=
  Ip p U Dlo - (match Dhi with | none => 0 | some D => Ip p U D)

namespace MDisks

open Classical in
/-- `Ψ` of Proposition 8.32 (paper:2330-2333) with the limits in `ℤ`; a count vector `m` has one
entry `≤ 2` for each nonempty `I ⊆ {0,1,2}`. -/
def Psi (D : MDisks) (Dlo : ℝ) (Dhi : Option ℝ) : ℝ :=
  max 0 (∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card *
    ∑ m : {I : Finset (Fin 3) // I.Nonempty} → Fin 3,
      if ∀ j : Fin 3, ((∑ I ∈ Finset.univ.filter
          (fun I : {I : Finset (Fin 3) // I.Nonempty} => j ∈ I.1), (m I : ℕ) : ℕ) : ℤ) ≤ D.lim e j
      then (∏ I, D.alpha e I.1 ^ (m I : ℕ) / ((m I : ℕ).factorial : ℝ)) *
        IpBin (2 * (∑ I, (m I : ℕ)) + 7) (D.Ueps e) Dlo Dhi
      else 0)

/-- The conditions that the proof of Proposition 8.32 uses at one point `(ξ₁, ξ₂, η, D)`
(Lemmas 8.27(b), 8.28): with `ξ₃ = (1,0)`, `σ_j`, `σ̄_j` of (8.19), the lower disk contains
`B(ξ_j, σ_j)` and the upper disk lies in `B(ξ_j, σ̄_j)`, and the limits respect the marked points
inside these disks; `-1 ≤ kUp j` and the upper count condition are read in `ℤ`. -/
structure Admissible (κ c : ℝ) (D : MDisks) (ξ1 ξ2 : Pt) (η Dsz : ℝ) : Prop where
  centre3 : D.a 2 = (1, 0)
  nested : ∀ j, D.rLow j ≤ D.rUp j ∧ D.kUp j ≤ (D.kLow j : ℤ) ∧ -1 ≤ D.kUp j ∧ 0 < D.rUp j
  low_ok : ∀ j : Fin 3,
    let x : Fin 3 → Pt := ![ξ1, ξ2, (1, 0)]
    let others : Fin 3 → Pt := ![(0, 0), x (j + 1), x (j + 2)]
    let σj := 2 * η + euclidDist (x j) (0, 0) / κ - 1 - c / (κ * Dsz)
    (D.rLow j ≤ 0 → σj ≤ 0 ∧ D.kLow j = 2) ∧
    (0 < D.rLow j → cdisk (x j) σj ⊆ cdisk (D.a j) (D.rLow j) ∧
      (Finset.univ.filter fun i => euclidDist (others i) (x j) ≤ σj).card + D.kLow j ≤ 2)
  up_ok : ∀ j : Fin 3,
    let x : Fin 3 → Pt := ![ξ1, ξ2, (1, 0)]
    let others : Fin 3 → Pt := ![(0, 0), x (j + 1), x (j + 2)]
    let θj := min (euclidDist (x (j + 1)) (x j) - euclidDist (x (j + 1)) (0, 0))
      (euclidDist (x (j + 2)) (x j) - euclidDist (x (j + 2)) (0, 0))
    let σbar := 1 + θj / κ - 2 * η
    cdisk (D.a j) (D.rUp j) ⊆ cdisk (x j) σbar ∧
      2 ≤ ((Finset.univ.filter fun i => euclidDist (others i) (x j) ≤ σbar).card : ℤ) + D.kUp j

end MDisks

/-- The closed square `[x0, x0 + h] × [y0, y0 + h]`, the paper's `Z` (paper:2310). -/
def csqr (x0 y0 h : ℝ) : Set Pt := Icc x0 (x0 + h) ×ˢ Icc y0 (y0 + h)

/-- A cell `(Z₁, Z₂, level, size bin)` of Proposition 8.32 with `μ_Z ≤ |Z ∩ B(o,1)|`; `adm`
quantifies over the closed squares, so that the reflection in the first axis maps cells to
cells. -/
structure MCell (κ c : ℝ) where
  x1 : ℝ
  y1 : ℝ
  x2 : ℝ
  y2 : ℝ
  h : ℝ
  μ1 : ℝ
  μ2 : ℝ
  ηlo : ℝ
  ηhi : ℝ
  Dlo : ℝ
  Dhi : Option ℝ
  Ψ : ℝ
  h_pos : 0 < h
  η_le : 0 ≤ ηlo ∧ ηlo < ηhi
  D_pos : 0 < Dlo ∧ ∀ D ∈ Dhi, Dlo < D
  μ1_le : 0 ≤ μ1 ∧ μ1 ≤ area (sqr x1 y1 h ∩ cdisk (0, 0) 1)
  μ2_le : 0 ≤ μ2 ∧ μ2 ≤ area (sqr x2 y2 h ∩ cdisk (0, 0) 1)
  adm : ∀ ξ1 ∈ csqr x1 y1 h ∩ cdisk (0, 0) 1, ∀ ξ2 ∈ csqr x2 y2 h ∩ cdisk (0, 0) 1,
    ∀ η ∈ Ioc ηlo ηhi, ∃ D : MDisks,
      (∀ Dsz, Dlo ≤ Dsz → (∀ D' ∈ Dhi, Dsz ≤ D') → D.Admissible κ c ξ1 ξ2 η Dsz) ∧
      Ψ ≤ D.Psi Dlo Dhi

/-- The cell as a subset of the positions of `ξ₁`, `ξ₂`, the level and the size. -/
def MCell.region {κ c : ℝ} (C : MCell κ c) : Set ((Pt × Pt) × ℝ × ℝ) :=
  (sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi ×ˢ
    {D | C.Dlo < D ∧ ∀ D' ∈ C.Dhi, D ≤ D'}

/-- A finite family of pairwise disjoint cells of Proposition 8.32. -/
structure MCells (κ c : ℝ) where
  cells : List (MCell κ c)
  disj : cells.Pairwise fun C C' => Disjoint C.region C'.region

/-- `(πκ/2) ∑ μ_{Z₁} μ_{Z₂} (η_l - η_{l-1}) Ψ` (8.23) (paper:2334-2336). -/
def MCells.value {κ c : ℝ} (C : MCells κ c) : ℝ :=
  Real.pi * κ / 2 * (C.cells.map fun D => D.μ1 * D.μ2 * (D.ηhi - D.ηlo) * D.Ψ).sum

end

end TSPConstant
