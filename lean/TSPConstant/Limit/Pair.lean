/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib
import TSPConstant.OKeefe.Defs

/-!
# Plane objects and the pair integral `J`

Frozen definitions of the interface (BLUEPRINT.md Section 5.3, AP:306-361): disks, rings and
areas in the plane, the Poisson weights, and the integral `J` of (4.2) in the polar form (5.4)
of Proposition 5.1 (paper:596-614), with the size integral `I_p` used by the other cell terms.

`Pt = ℝ × ℝ` carries the maximum norm in Mathlib, so distances and disks use O'Keefe's
`euclidDist`. `cdisk p r` is empty for `r < 0`, whereas `BHHBounds.disk p r` is the disk of
radius `|r|`; the degree term relies on the empty disk.

`Theta`, `J_def` and `Ip` are Bochner integrals, which are `0` for an integrand that is not
integrable; `Limit/PairFacts` proves the integrability that gives them their intended meaning.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-- The closed disk; empty for a negative radius. -/
def cdisk (p : Pt) (r : ℝ) : Set Pt := {q | euclidDist q p ≤ r}

/-- The ring `{q : s < |q - p| ≤ s'}`. -/
def annulus (p : Pt) (s s' : ℝ) : Set Pt := {q | s < euclidDist q p ∧ euclidDist q p ≤ s'}

/-- The area of a plane set. -/
def area (A : Set Pt) : ℝ := (volume A).toReal

/-- The lens area `Λ(s, t, ρ)` (paper:593). -/
def lens (s t ρ : ℝ) : ℝ := area (cdisk (0, 0) s ∩ cdisk (ρ, 0) t)

/-- The Poisson weight `e^{-A} A^k / k!`. -/
def pw (A : ℝ) (k : ℕ) : ℝ := Real.exp (-A) * A ^ k / (k.factorial : ℝ)

/-- `Q(k, A) = P(Poi(A) ≤ k)`, and `0` for `k < 0` (paper:594). -/
def poiCdf (k : ℤ) (A : ℝ) : ℝ := ∑ j ∈ Finset.range (k + 1).toNat, pw A j

/-- `a(ρ) = (ρ - c)/κ` (paper:591). -/
def aJ (κ c ρ : ℝ) : ℝ := (ρ - c) / κ

/-- `G(s, t; ρ)` of (5.1) (paper:596-599), with the limits `2 - [ρ ≤ s]`, `2 - [ρ ≤ t]` of the
finite-n events; the paper's `2 - [s > ρ]` differs only at `s = ρ`. -/
def GJ (s t ρ : ℝ) : ℝ :=
  let A12 := lens s t ρ
  let A1 := Real.pi * s ^ 2 - A12
  let A2 := Real.pi * t ^ 2 - A12
  let n1 : ℤ := if ρ ≤ s then 1 else 2
  let n2 : ℤ := if ρ ≤ t then 1 else 2
  ∑ m ∈ Finset.range 3, pw A12 m * poiCdf (n1 - m) A1 * poiCdf (n2 - m) A2

/-- `Θ(a)` of (5.2), as an integral (paper:601-603; Mathlib has no `erfc`). -/
def Theta (a : ℝ) : ℝ := ∫ s in Ioi a, Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2)

/-- `E^{o,u}[w(o,u)]` of (5.3) (paper:608-610). -/
def Ew (κ c ρ : ℝ) : ℝ :=
  κ * (2 * Theta (aJ κ c ρ) + ∫ s in (0 : ℝ)..aJ κ c ρ, GJ s (aJ κ c ρ - s) ρ)

/-- **`J` in the polar form (5.4)**, the interface object of the pair term. -/
def J_def (κ c : ℝ) : ℝ := ∫ ρ in Ioi (0 : ℝ), 2 * Real.pi * ρ * Ew κ c ρ

/-- The size integral `I_p(U, r₀) = 2 ∫_{r₀}^∞ r^{p-1} e^{-r²U} dr`, which is
`U^{-p/2} Γ(p/2, U r₀²)` (paper:848-851, :1410, :1673-1678, :2307). -/
def Ip (p : ℕ) (U r0 : ℝ) : ℝ := 2 * ∫ r in Ioi r0, r ^ (p - 1) * Real.exp (-(r ^ 2 * U))

end

end TSPConstant
