/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Pair

/-!
# The gap term: the data of the sum (8.15)

Frozen definitions of the interface (BLUEPRINT.md Section 5.3, AP:652-756): the cells
`a < d₁ ≤ a'`, `b < d₂ ≤ b'`, `s < d₃ ≤ s'` (paper:2038-2041), the alternating corner sum (8.12),
the probabilities `G0` and `Gu` of Lemma 8.23 (`lem:Gform`, paper:2055-2073), the bound `N̄_ξ(C)`
of (8.14) (Proposition 8.24, `prop:gapcells`, paper:2081-2083) and the right side of (8.15)
(paper:2113-2116).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

/-- A cell `a < d₁ ≤ a'`, `b < d₂ ≤ b'`, `s < d₃ ≤ s'` (paper:2038-2041). -/
structure GapCell where
  a : ℝ
  a' : ℝ
  b : ℝ
  b' : ℝ
  s : ℝ
  s' : ℝ

/-- The cell as a box of `(d₁, d₂, d₃)`. -/
def GapCell.box (C : GapCell) : Set (ℝ × ℝ × ℝ) := Ioc C.a C.a' ×ˢ Ioc C.b C.b' ×ˢ Ioc C.s C.s'

/-- The corner `e` of a cell. -/
def GapCell.corner (C : GapCell) (e : Fin 3 → Bool) : Fin 3 → ℝ :=
  ![if e 0 then C.a' else C.a, if e 1 then C.b' else C.b, if e 2 then C.s' else C.s]

/-- The alternating corner sum (8.12) (paper:2050-2052). -/
def cornerSum (C : GapCell) (f : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∑ e : Fin 3 → Bool, (-1 : ℝ) ^ (Finset.univ.filter fun i => e i = true).card * f (C.corner e)

/-- Running maxima: `d_k > r_k` for `k = 1, 2, 3` iff `d_k > max_{j ≤ k} r_j`, since
`d₁ ≤ d₂ ≤ d₃`. -/
def runMax (r : Fin 3 → ℝ) : Fin 3 → ℝ := ![r 0, max (r 0) (r 1), max (max (r 0) (r 1)) (r 2)]

/-- `P^o(d₁ > r₁, d₂ > r₂, d₃ > r₃)` (Lemma 8.23 with `τ = 0`). -/
def G0 (r : Fin 3 → ℝ) : ℝ :=
  let R := runMax r
  let D2 := Real.pi * (R 1 ^ 2 - R 0 ^ 2)
  let D3 := Real.pi * (R 2 ^ 2 - R 1 ^ 2)
  Real.exp (-(Real.pi * R 2 ^ 2)) * (1 + D2 + D3 + D2 * D3 + D3 ^ 2 / 2)

open Classical in
/-- `G(r₁, r₂, r₃, τ; ρ)` of Lemma 8.23 (paper:2055-2073): seven Poisson counts, three rings
around `o` split by `B(u, τ)` and the part of `B(u, τ)` outside `B(o, r₍₃₎)`. -/
def Gu (r : Fin 3 → ℝ) (τ ρ : ℝ) : ℝ :=
  let R := runMax r
  let Rp : Fin 3 → ℝ := ![0, R 0, R 1]
  let Lam : Fin 3 → ℝ := fun i => lens (R i) τ ρ - lens (Rp i) τ ρ
  let Del : Fin 3 → ℝ := fun i => Real.pi * (R i ^ 2 - Rp i ^ 2) - Lam i
  let Lam4 := Real.pi * τ ^ 2 - lens (R 2) τ ρ
  Real.exp (-(Real.pi * R 2 ^ 2 + Lam4)) *
    ∑ p : Fin 4 → Fin 3, ∑ q : Fin 3 → Fin 3,
      if (∀ i : Fin 3, (∑ j ∈ Finset.univ.filter (· ≤ i),
            ((p (Fin.castSucc j) : ℕ) + (q j : ℕ))) + (if ρ ≤ R i then 1 else 0) ≤ (i : ℕ)) ∧
          (∑ j, (p j : ℕ)) + (if ρ ≤ τ then 1 else 0) ≤ 2
      then (∏ i : Fin 3, Lam i ^ (p (Fin.castSucc i) : ℕ) /
              ((p (Fin.castSucc i) : ℕ).factorial : ℝ)) *
            (Lam4 ^ (p 3 : ℕ) / ((p 3 : ℕ).factorial : ℝ)) *
            ∏ i : Fin 3, Del i ^ (q i : ℕ) / ((q i : ℕ).factorial : ℝ)
      else 0

/-- The data of Proposition 8.24 for one cell and one level `ξ`: `L` rings of width `h` from `a` to
`ρ̄ = a + L h`, the bins `σ 0 = s < … < σ m = s'` of `d₃(o)`, and the thresholds `τ l i`. -/
structure NbarData (κ c ξ : ℝ) (C : GapCell) where
  h : ℝ
  ε : ℝ
  L : ℕ
  m : ℕ
  σ : ℕ → ℝ
  τ : ℕ → ℕ → ℝ
  h_pos : 0 < h
  ε_pos : 0 < ε
  ε_lt : ε < h
  edges_mult : ∃ k : Fin 6 → ℤ, C.a = k 0 * h ∧ C.a' = k 1 * h ∧ C.b = k 2 * h ∧
    C.b' = k 3 * h ∧ C.s = k 4 * h ∧ C.s' = k 5 * h
  σ_mult : ∀ i ≤ m, ∃ k : ℤ, σ i = k * h
  σ_zero : σ 0 = C.s
  σ_last : σ m = C.s'
  σ_lt : ∀ i < m, σ i < σ (i + 1)
  g_pos : 0 < (C.a + L * h - c - ξ) / κ - C.s'
  τ_le : ∀ l < L, ∀ i < m, 0 ≤ τ l i ∧
    τ l i ≤ max 0 ((C.a + l * h - c - ξ) / κ - ε - σ (i + 1))

/-- `N̄_ξ(C)` of (8.14) (paper:2081-2083). -/
def NbarData.value {κ c ξ : ℝ} {C : GapCell} (N : NbarData κ c ξ C) : ℝ :=
  let ρbar := C.a + N.L * N.h
  let g := (ρbar - c - ξ) / κ - C.s'
  (∑ l ∈ Finset.range N.L, Real.pi * ((C.a + (l + 1) * N.h) ^ 2 - (C.a + l * N.h) ^ 2) *
      ∑ i ∈ Finset.range N.m,
        cornerSum { C with s := N.σ i, s' := N.σ (i + 1) }
          (fun r => Gu r (N.τ l i) (C.a + l * N.h + N.ε))) +
    κ * max κ (ρbar / g) * Real.exp (-(Real.pi * g ^ 2)) *
      (Real.pi ^ 2 * g ^ 4 / 2 + 2 * Real.pi * g ^ 2 + 3)

/-- One cell of the sum (8.15) with its lower bound `P̲(C) ≤ P^o(C)` and the data at every
level. -/
structure GapEntry (κ c : ℝ) {nlev : ℕ} (ξ : Fin nlev → ℝ) where
  C : GapCell
  Plow : ℝ
  nb : ∀ j : Fin nlev, NbarData κ c (ξ j) C
  cell_ok : 0 ≤ C.a ∧ C.a < C.a' ∧ 0 ≤ C.b ∧ C.b < C.b' ∧ 0 ≤ C.s ∧ C.s < C.s'
  Plow_le : Plow ≤ cornerSum C G0

/-- The data of (8.15): levels `0 < ξ 0 < ξ 1 < …` and pairwise disjoint cells. -/
structure GapData (κ c : ℝ) where
  nlev : ℕ
  ξ : Fin nlev → ℝ
  ξ_pos : ∀ j, 0 < ξ j
  ξ_mono : StrictMono ξ
  cells : List (GapEntry κ c ξ)
  disj : cells.Pairwise fun E E' => Disjoint E.C.box E'.C.box

/-- The right side of (8.15) (paper:2113-2116). -/
def GapData.value {κ c : ℝ} (A : GapData κ c) : ℝ :=
  ∑ j : Fin A.nlev, (A.ξ j - (if h : (j : ℕ) = 0 then 0 else A.ξ ⟨j - 1, by omega⟩)) *
    (A.cells.map fun E => max (E.Plow - (E.nb j).value / 2) 0).sum

end

end TSPConstant
