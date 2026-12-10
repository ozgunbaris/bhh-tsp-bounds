/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Pair

/-!
# Triangles: the cell structures of `T`, `T₂` and `T₃`

Frozen definitions of the interface (BLUEPRINT.md Section 5.3, AP:363-650).

* `TData`, `TData.Admissible`, `TCell`, `TCells`: Definition 6.4 (`def:data`, paper:853-866) with
  Lemma 6.1 (`lem:pieces`) and the cells of Proposition 6.7 (`prop:Tcells`, paper:961-990).
* `T2Data`, `T2Cells`: Proposition 8.9 (`prop:scale2`) and Proposition 8.12 (`prop:cells2`).
* `T3Data`, `T3Cells`: Proposition 8.15 (`prop:scale3`) and Proposition 8.18 (`prop:cells3`).

A cell is a half-open square of shapes `z ∈ D` times a level interval `(ζlo, ζhi]`; at every point
of the cell some admissible data have value at least the cell's `Ψ`. The objects contain no
probability; their only measure is Lebesgue measure on the plane through `area`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-! ## `T` (Propositions 6.5 and 6.7) -/

/-- The domain `D` of shapes (paper:790-793). -/
def shapeD : Set Pt := {z | 0 ≤ z.2 ∧ z.1 ≤ 1 / 2 ∧ (1 - z.1) ^ 2 + z.2 ^ 2 ≤ 1}

/-- The triangle `(0,0), (1,0), z`. -/
def triV (z : Pt) : Fin 3 → Pt := ![(0, 0), (1, 0), z]

/-- The side `λ_ij`. -/
def side (z : Pt) (i j : Fin 3) : ℝ := euclidDist (triV z i) (triV z j)

/-- The longer side `μ_i` at vertex `i`. -/
def longSide (z : Pt) (i : Fin 3) : ℝ := max (side z i (i + 1)) (side z i (i + 2))

/-- The area of the union of disks of radii `r i` at the points `x i`. -/
def unionArea (x : Fin 3 → Pt) (r : Fin 3 → ℝ) : ℝ := area (⋃ i, cdisk (x i) (r i))

/-- A strip of Lemma 6.1 at vertex `i`: `sLo < t_i ≤ sHi`, `t_{i+1} > b1`, `t_{i+2} > b2`, with an
upper bound `Ubar` of the union area and a lower bound `Dlow` of the ring area. -/
structure TStrip where
  sLo : ℝ
  sHi : ℝ
  b1 : ℝ
  b2 : ℝ
  Ubar : ℝ
  Dlow : ℝ

/-- The radii of a strip at the three vertices. -/
def TStrip.radii (i : Fin 3) (s : TStrip) : Fin 3 → ℝ :=
  fun j => if j = i then s.sLo else if j = i + 1 then s.b1 else s.b2

/-- The data of Definition 6.4 (paper:853-866); `aPair k` is `ā` of the pair opposite vertex `k`. -/
structure TData where
  aPair : Fin 3 → ℝ
  mu : Fin 3 → ℝ
  rbar : ℝ
  tauPlus : Fin 3 → ℝ
  Uplus : ℝ
  strips : Fin 3 → List TStrip

/-- `τ̄_i = (ā_ij + ā_ik - ā_jk)/2`. -/
def TData.tauBar (D : TData) (i : Fin 3) : ℝ :=
  (D.aPair (i + 1) + D.aPair (i + 2) - D.aPair i) / 2

/-- The value `Ψ` of the data (paper:864-866). -/
def TData.value (D : TData) : ℝ :=
  Ip 5 D.Uplus D.rbar + ∑ i, ((D.strips i).map fun s =>
    Ip 5 s.Ubar D.rbar - Ip 5 (s.Ubar + s.Dlow) D.rbar).sum

/-- Admissibility of the data at `(z, ζ)`: Definition 6.4 with Lemma 6.1, strips of one vertex
allowed in any order with disjoint ranges. -/
structure TData.Admissible (κ c : ℝ) (D : TData) (z : Pt) (ζ : ℝ) : Prop where
  aPair_ge : ∀ k, 2 * ζ + side z (k + 1) (k + 2) / κ ≤ D.aPair k
  mu_ge : ∀ i, longSide z i ≤ D.mu i
  rbar_ge : -c / (2 * κ * ζ) ≤ D.rbar
  tauPlus_ge : ∀ i, max (D.tauBar i) (D.mu i) ≤ D.tauPlus i
  Uplus_ge : unionArea (triV z) D.tauPlus ≤ D.Uplus
  strip_ok : ∀ i, ∀ s ∈ D.strips i, D.mu i ≤ s.sLo ∧ s.sLo < s.sHi ∧ s.sHi ≤ D.tauBar i ∧
    max (D.aPair (i + 2) - s.sLo) (D.mu (i + 1)) ≤ s.b1 ∧
    max (D.aPair (i + 1) - s.sLo) (D.mu (i + 2)) ≤ s.b2 ∧
    unionArea (triV z) (s.radii i) ≤ s.Ubar ∧ 0 ≤ s.Dlow ∧
    s.Dlow ≤ area (annulus (triV z i) s.sLo s.sHi \
      (cdisk (triV z (i + 1)) s.b1 ∪ cdisk (triV z (i + 2)) s.b2))
  strip_disj : ∀ i, (D.strips i).Pairwise fun s s' =>
    Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)

/-- A half-open square. -/
def sqr (x0 y0 h : ℝ) : Set Pt := Ico x0 (x0 + h) ×ˢ Ico y0 (y0 + h)

/-- A cell of Proposition 6.7: at every point some admissible data have value at least `Ψ`
(the data may depend on the point, as the bin edges of Proposition 8.18 do). -/
structure TCell (κ c : ℝ) where
  x0 : ℝ
  y0 : ℝ
  h : ℝ
  ζlo : ℝ
  ζhi : ℝ
  Ψ : ℝ
  h_pos : 0 < h
  ζlo_pos : 0 < ζlo
  ζ_lt : ζlo < ζhi
  sub : sqr x0 y0 h ⊆ shapeD
  adm : ∀ z ∈ sqr x0 y0 h, ∀ ζ ∈ Ioc ζlo ζhi, ∃ D : TData, D.Admissible κ c z ζ ∧ Ψ ≤ D.value

/-- The cell as a subset of `D × (0, ∞)`. -/
def TCell.region {κ c : ℝ} (C : TCell κ c) : Set (Pt × ℝ) := sqr C.x0 C.y0 C.h ×ˢ Ioc C.ζlo C.ζhi

/-- A finite family of pairwise disjoint cells. -/
structure TCells (κ c : ℝ) where
  cells : List (TCell κ c)
  disj : cells.Pairwise fun C C' => Disjoint C.region C'.region

/-- `4πκ ∑ h² (ζ_l - ζ_{l-1}) Ψ` (paper:981). -/
def TCells.value {κ c : ℝ} (C : TCells κ c) : ℝ :=
  4 * Real.pi * κ * (C.cells.map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * D.Ψ).sum

/-! ## `T₂` (Propositions 8.9 and 8.12) -/

/-- Near vertex of the open vertex `k` on `D` (paper:1394-1396), indices from `0`. -/
def nearV : Fin 3 → Fin 3 := ![2, 2, 0]

/-- Far vertex of the open vertex `k` on `D` (paper:1394-1396), indices from `0`. -/
def farV : Fin 3 → Fin 3 := ![1, 0, 1]

/-- `U(x_e, x_f)` of Lemma 8.7: `B(v_e, x_e) ∪ B(v_f, x_f) ∪ B(v_k, μ_k)`. -/
def U2 (z : Pt) (k : Fin 3) (xe xf : ℝ) : ℝ :=
  area (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf ∪
    cdisk (triV z k) (longSide z k))

/-- `Λ(x_e, x_f)` of Lemma 8.7: `B(v_k, μ_k)` outside the other two disks. -/
def Lam2 (z : Pt) (k : Fin 3) (xe xf : ℝ) : ℝ :=
  area (cdisk (triV z k) (longSide z k) \
    (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf))

/-- A strip of Proposition 8.9. -/
structure T2Strip where
  sLo : ℝ
  sHi : ℝ
  b : ℝ
  Ubar : ℝ
  L : ℝ
  Dlow : ℝ
  Lring : ℝ

/-- The numbers of Proposition 8.9 (paper:1414-1427). -/
structure T2Data where
  abar : ℝ
  Ae : ℝ
  Af : ℝ
  rbar : ℝ
  s0 : ℝ
  U0 : ℝ
  L0 : ℝ
  strips : List T2Strip

/-- The bracket of Proposition 8.9. -/
def T2Data.value (D : T2Data) : ℝ :=
  D.L0 * Ip 7 D.U0 D.rbar + (D.strips.map fun s =>
    s.L * (Ip 7 s.Ubar D.rbar - Ip 7 (s.Ubar + s.Dlow) D.rbar) + s.Lring * Ip 7 s.Ubar D.rbar).sum

/-- The hypotheses of Proposition 8.9 at `(z, ζ)` for the open vertex `k`. -/
structure T2Data.Admissible (κ c : ℝ) (D : T2Data) (k : Fin 3) (z : Pt) (ζ : ℝ) : Prop where
  abar_ge : 2 * ζ + side z (nearV k) (farV k) / κ ≤ D.abar
  Ae_ge : max (longSide z (nearV k)) (2 * ζ + side z (nearV k) k / κ - longSide z k) ≤ D.Ae
  Af_ge : max (longSide z (farV k)) (2 * ζ + (1 - κ) * longSide z k / κ) ≤ D.Af
  rbar_ge : -c / (2 * κ * ζ) ≤ D.rbar
  s0_ge : max D.Ae (D.abar - D.Af) ≤ D.s0
  U0_ge : U2 z k D.s0 D.Af ≤ D.U0
  L0_le : 0 ≤ D.L0 ∧ D.L0 ≤ Lam2 z k D.s0 D.Af
  strip_ok : ∀ s ∈ D.strips, D.Ae ≤ s.sLo ∧ s.sLo < s.sHi ∧ s.sHi ≤ D.s0 ∧
    max (D.abar - s.sLo) D.Af ≤ s.b ∧ U2 z k s.sLo s.b ≤ s.Ubar ∧
    0 ≤ s.L ∧ s.L ≤ Lam2 z k s.sHi s.b ∧
    0 ≤ s.Dlow ∧ s.Dlow ≤ area (annulus (triV z (nearV k)) s.sLo s.sHi \
      (cdisk (triV z (farV k)) s.b ∪ cdisk (triV z k) (longSide z k))) ∧
    0 ≤ s.Lring ∧ s.Lring ≤ area ((annulus (triV z (nearV k)) s.sLo s.sHi ∩
      cdisk (triV z k) (longSide z k)) \ cdisk (triV z (farV k)) s.b)
  strip_disj : D.strips.Pairwise fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)

/-- A cell of Proposition 8.12, one lower value per open vertex. -/
structure T2Cell (κ c : ℝ) where
  x0 : ℝ
  y0 : ℝ
  h : ℝ
  ζlo : ℝ
  ζhi : ℝ
  Ψ : Fin 3 → ℝ
  h_pos : 0 < h
  ζlo_pos : 0 < ζlo
  ζ_lt : ζlo < ζhi
  sub : sqr x0 y0 h ⊆ shapeD
  adm : ∀ z ∈ sqr x0 y0 h, ∀ ζ ∈ Ioc ζlo ζhi, ∀ k : Fin 3,
    ∃ D : T2Data, D.Admissible κ c k z ζ ∧ Ψ k ≤ D.value

/-- The cell as a subset of `D × (0, ∞)`. -/
def T2Cell.region {κ c : ℝ} (C : T2Cell κ c) : Set (Pt × ℝ) :=
  sqr C.x0 C.y0 C.h ×ˢ Ioc C.ζlo C.ζhi

/-- A finite family of pairwise disjoint cells of Proposition 8.12. -/
structure T2Cells (κ c : ℝ) where
  cells : List (T2Cell κ c)
  disj : cells.Pairwise fun C C' => Disjoint C.region C'.region

/-- `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` (paper:1513). -/
def T2Cells.value {κ c : ℝ} (C : T2Cells κ c) : ℝ :=
  4 * Real.pi * κ * (C.cells.map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum

/-! ## `T₃` (Propositions 8.15 and 8.18) -/

/-- `Λ(ρ; x_e, x_f)` of Lemma 8.13: `B(v_k, ρ)` outside `B(v_e, x_e) ∪ B(v_f, x_f)`. -/
def Lam3 (z : Pt) (k : Fin 3) (ρ xe xf : ℝ) : ℝ :=
  area (cdisk (triV z k) ρ \ (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf))

/-- `U(ρ; x_e, x_f)` of Lemma 8.13. -/
def U3 (z : Pt) (k : Fin 3) (ρ xe xf : ℝ) : ℝ :=
  area (cdisk (triV z (nearV k)) xe ∪ cdisk (triV z (farV k)) xf ∪ cdisk (triV z k) ρ)

/-- `A_e(ϑ)` of (8.10) (paper:1668-1671). -/
def AeFun (κ ζ : ℝ) (z : Pt) (k : Fin 3) (ϑ : ℝ) : ℝ :=
  max (longSide z (nearV k)) (2 * ζ + side z (nearV k) k / κ - ϑ)

/-- `A_f(ϑ)` of (8.10) (paper:1668-1671). -/
def AfFun (κ ζ : ℝ) (z : Pt) (k : Fin 3) (ϑ : ℝ) : ℝ :=
  max (longSide z (farV k)) (2 * ζ + longSide z k / κ - ϑ)

/-- A strip of Proposition 8.15. -/
structure T3Strip where
  sLo : ℝ
  sHi : ℝ
  b : ℝ
  L : ℝ
  R : ℝ
  Ubar : ℝ
  Dlow : ℝ

/-- A high bin `(lo, hi]` of `t_k / r` with its quadrant and strips (Proposition 8.15). -/
structure T3High where
  lo : ℝ
  hi : ℝ
  Ae : ℝ
  Af : ℝ
  s0 : ℝ
  L0 : ℝ
  R0 : ℝ
  U0 : ℝ
  strips : List T3Strip

/-- A low bin `(lo, hi]` below `ν_k` (Proposition 8.15). -/
structure T3Low where
  lo : ℝ
  hi : ℝ
  Ae : ℝ
  Af : ℝ
  s : ℝ
  L : ℝ
  R : ℝ
  Ubar : ℝ

/-- The numbers of Proposition 8.15. -/
structure T3Data where
  abar : ℝ
  rbar : ℝ
  high : List T3High
  low : List T3Low

/-- `Υ = R (2L + R)/2`. -/
def ups (L R : ℝ) : ℝ := R * (2 * L + R) / 2

/-- `Υ' = R (3L² + 3LR + R²)/6`. -/
def ups3 (L R : ℝ) : ℝ := R * (3 * L ^ 2 + 3 * L * R + R ^ 2) / 6

/-- The right side of Proposition 8.15 without the factor `κ`. -/
def T3Data.value (D : T3Data) : ℝ :=
  (D.high.map fun B => ups B.L0 B.R0 * Ip 9 B.U0 D.rbar +
    (B.strips.map fun s =>
      ups s.L s.R * (Ip 9 s.Ubar D.rbar - Ip 9 (s.Ubar + s.Dlow) D.rbar)).sum).sum +
  (D.low.map fun B => ups3 B.L B.R * Ip 11 B.Ubar D.rbar).sum

/-- The hypotheses of Proposition 8.15 at `(z, ζ)` for the open vertex `k`, with bins in any order
and disjoint ranges; the first high bin has `lo < ν_k`, so `θ = max lo ν_k`. -/
structure T3Data.Admissible (κ c : ℝ) (D : T3Data) (k : Fin 3) (z : Pt) (ζ : ℝ) : Prop where
  abar_ge : 2 * ζ + side z (nearV k) (farV k) / κ ≤ D.abar
  rbar_ge : -c / (2 * κ * ζ) ≤ D.rbar
  high_ok : ∀ B ∈ D.high, 0 ≤ B.lo ∧ B.lo < B.hi ∧ side z (nearV k) k ≤ B.hi ∧
    B.hi ≤ longSide z k ∧
    AeFun κ ζ z k (max B.lo (side z (nearV k) k)) ≤ B.Ae ∧
    AfFun κ ζ z k (max B.lo (side z (nearV k) k)) ≤ B.Af ∧
    max B.Ae (D.abar - B.Af) ≤ B.s0 ∧
    0 ≤ B.L0 ∧ B.L0 ≤ Lam3 z k B.lo B.s0 B.Af ∧
    0 ≤ B.R0 ∧ B.R0 ≤ Lam3 z k B.hi B.s0 B.Af - Lam3 z k B.lo B.s0 B.Af ∧
    U3 z k B.hi B.s0 B.Af ≤ B.U0 ∧
    (∀ s ∈ B.strips, B.Ae ≤ s.sLo ∧ s.sLo < s.sHi ∧ s.sHi ≤ B.s0 ∧
      max (D.abar - s.sLo) B.Af ≤ s.b ∧
      0 ≤ s.L ∧ s.L ≤ Lam3 z k B.lo s.sHi s.b ∧
      0 ≤ s.R ∧ s.R ≤ Lam3 z k B.hi s.sHi s.b - Lam3 z k B.lo s.sHi s.b ∧
      U3 z k B.hi s.sLo s.b ≤ s.Ubar ∧ 0 ≤ s.Dlow ∧
      s.Dlow ≤ area (annulus (triV z (nearV k)) s.sLo s.sHi \
        (cdisk (triV z (farV k)) s.b ∪ cdisk (triV z k) B.hi))) ∧
    B.strips.Pairwise fun s s' => Disjoint (Ioc s.sLo s.sHi) (Ioc s'.sLo s'.sHi)
  high_disj : D.high.Pairwise fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)
  low_ok : ∀ B ∈ D.low, 0 < B.lo ∧ B.lo < B.hi ∧ B.hi ≤ side z (nearV k) k ∧
    AeFun κ ζ z k B.lo ≤ B.Ae ∧ AfFun κ ζ z k B.lo ≤ B.Af ∧ max B.Ae (D.abar - B.Af) ≤ B.s ∧
    0 ≤ B.L ∧ B.L ≤ Lam3 z k B.lo B.s B.Af ∧ U3 z k B.hi B.s B.Af ≤ B.Ubar ∧
    0 ≤ B.R ∧ B.R ≤ Lam3 z k B.hi B.s B.Af - Lam3 z k B.lo B.s B.Af
  low_disj : D.low.Pairwise fun B B' => Disjoint (Ioc B.lo B.hi) (Ioc B'.lo B'.hi)

/-- A cell of Proposition 8.18. -/
structure T3Cell (κ c : ℝ) where
  x0 : ℝ
  y0 : ℝ
  h : ℝ
  ζlo : ℝ
  ζhi : ℝ
  Ψ : Fin 3 → ℝ
  h_pos : 0 < h
  ζlo_pos : 0 < ζlo
  ζ_lt : ζlo < ζhi
  sub : sqr x0 y0 h ⊆ shapeD
  adm : ∀ z ∈ sqr x0 y0 h, ∀ ζ ∈ Ioc ζlo ζhi, ∀ k : Fin 3,
    ∃ D : T3Data, D.Admissible κ c k z ζ ∧ Ψ k ≤ D.value

/-- The cell as a subset of `D × (0, ∞)`. -/
def T3Cell.region {κ c : ℝ} (C : T3Cell κ c) : Set (Pt × ℝ) :=
  sqr C.x0 C.y0 C.h ×ˢ Ioc C.ζlo C.ζhi

/-- A finite family of pairwise disjoint cells of Proposition 8.18. -/
structure T3Cells (κ c : ℝ) where
  cells : List (T3Cell κ c)
  disj : cells.Pairwise fun C C' => Disjoint C.region C'.region

/-- `4πκ ∑ h² (ζ_l - ζ_{l-1}) ∑_k Ψ_k` (Proposition 8.18). -/
def T3Cells.value {κ c : ℝ} (C : T3Cells κ c) : ℝ :=
  4 * Real.pi * κ * (C.cells.map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum

end

end TSPConstant
