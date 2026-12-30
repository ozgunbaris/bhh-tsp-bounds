/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Degree

/-!
# The claim term: the cells of `E°[C(o)]` (Proposition 5.12 of the proof note)

Frozen definitions of phase 2 (`lean_lower2/PLAN.md` Section 3.4, labels C5 to C8): a cell
`(Z₁, Z₂, level, size bin)` of Proposition 5.12 of `paper/proof_note_lower_06690_v2.md` carries a
list of boxes, one per joint class of the three nearest points `x₁, x₂, x₃` of `o`, and each box
carries the disks and caps of the phase-1 structure `MDisks` (one disk per centre and sign), so its
probability term is the phase-1 `MDisks.Psi`. The cell sum (5.7) is `ClaimCells.value`; it has the
form of the phase-1 `MCells.value`.

Notation (Lemmas 5.9 and 5.10, after scaling by `D = d₃(o)`): `ξ₃ = (1, 0)`, `ρ_j = |ξ_j|`,
`λ_ij = |ξ_i - ξ_j|`, `d_j = d₃(x_j)/D`, `μ_j = min_{i ≠ j} max(ρ_j, λ_ij)`. The classes of a centre
(Lemma 5.10): `A` (`d_j < ρ_j`, `o ∉ N₃(x_j)`), `B` (`d_j = ρ_j`, `o` the third nearest point of
`x_j`), `O` (`ρ_j < d_j ≤ μ_j`), `Cl` (`d_j > μ_j`, `x_j` closed in a triple with `o`) and `M`
(`d_j > ρ_j`, the union of `O` and `Cl` where closedness decides nothing). The class fixes the share
of the claim of `o` on `x_j` (`ClaimBox.shareOf`), and the partners of the box are `{x₁, x₂}` and
`{x_j, x₃}` for `pairF j` (`ClaimBox.IsPartner`). Lemma 5.9 gives the level conditions
`σ_j < d_j ≤ U_j` with `σ_j = η/s_j + ρ_j/κ - 1 - c/(κD)` and
`U_j = 1 + min_{i partner of j} ((λ_ij - ρ_i)/κ - η/s_i)`.

`ClaimBox.Admissible κ c b ξ₁ ξ₂ η D` is the list of conditions that the proof of Proposition 5.12
uses at one point `(ξ₁, ξ₂, η, D)` of a cell (steps 1 to 5):
* `nested`, `centre3`: the phase-1 conditions on the disks (`rLow ≤ rUp`, `kUp ≤ kLow`, `-1 ≤ kUp`,
  `0 < rUp`, centre of `x₃` at `(1, 0)`);
* `share_pos`: every share is positive (class `B` only at `x₃`);
* `partner_ok`: every pair `{x_j, x₃}` that can form a triple of `𝓕⁺` with `o` (each of `x_j`, `x₃`
  a nearest star point of the other, ties included) has no class `M` at its ends, and is a partner
  pair of the box when both ends are in class `Cl` (Lemma 5.10(d); a larger partner set lowers the
  claim);
* `low_ok`: the lower count condition gives `d_j > L_j`, `L_j = max(σ_j, class lower end)` (class
  lower ends: none for `A`, `ρ_j` for `O` and `M`, `μ_j` for `Cl`), in the form of the phase-1
  `MDisks.Admissible.low_ok` (Lemma 8.28 of the phase-1 paper);
* `up_ok`: the upper count condition gives `d_j ≤ H ≤ U_j`, with `d_j < H ≤ ρ_j` (strict, open disk,
  points counted strictly inside) for class `A` and `H ≤ μ_j` for class `O`;
* `classB_ok`: class `B` (only at `x₃`): both disks are `B(ξ₃, 1)` with caps `2 - K₃` and
  `1 - K₃`, `K₃ = #{i ≤ 1 : λ_i3 < 1}` (`nLt ξ₁ ξ₂ 2 1`, since `o` lies at distance exactly `1` from
  `ξ₃`), no star point at distance exactly `1`, and `σ₃ < 1 ≤ U₃`.

`ClaimBox.Exclusive` says that the boxes of a point have pairwise different class vectors and that
no centre uses class `M` together with `O` or `Cl`, so that the count events of different boxes are
disjoint up to null sets (step 6).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

/-- The classes of a centre of a box (Lemma 5.10 of the proof note). -/
inductive CClass
  | A
  | B
  | O
  | Cl
  | M
  deriving DecidableEq

/-- A box of Proposition 5.12: the disks and caps (phase-1 `MDisks`), the class of each centre,
and for `j ∈ {0, 1}` whether the triple `{o, x_j, x₃}` is counted as a triple of `𝓕⁺`
(`pairF 2` is not used). -/
structure ClaimBox where
  D : MDisks
  cls : Fin 3 → CClass
  pairF : Fin 3 → Bool

namespace ClaimBox

/-- The share of the claim of `o` on `x_j` in a class (Lemma 5.10, table): `1` in class `A`;
in class `B` `1/2` at `x₃` and `0` at `x₁`, `x₂`; in the classes `O`, `Cl`, `M` `1` at `x₃` and
`1/2` at `x₁`, `x₂`. -/
def shareOf (j : Fin 3) : CClass → ℝ
  | .A => 1
  | .B => if j = 2 then 1 / 2 else 0
  | .O => if j = 2 then 1 else 1 / 2
  | .Cl => if j = 2 then 1 else 1 / 2
  | .M => if j = 2 then 1 else 1 / 2

/-- The partner relation of a box on the centres: `{0, 1}` always, `{j, 2}` for `pairF j`. -/
def IsPartner (b : ClaimBox) (i j : Fin 3) : Prop :=
  (i ≠ 2 ∧ j ≠ 2 ∧ i ≠ j) ∨ (j = 2 ∧ i ≠ 2 ∧ b.pairF i = true) ∨
    (i = 2 ∧ j ≠ 2 ∧ b.pairF j = true)

/-- The positions `ξ₁, ξ₂, ξ₃ = (1, 0)`. -/
abbrev pos (ξ1 ξ2 : Pt) : Fin 3 → Pt := ![ξ1, ξ2, (1, 0)]

/-- The known points seen from centre `j`: `o` and the other two centres. -/
abbrev others (ξ1 ξ2 : Pt) (j : Fin 3) : Fin 3 → Pt :=
  ![(0, 0), pos ξ1 ξ2 (j + 1), pos ξ1 ξ2 (j + 2)]

/-- `ρ_j = |ξ_j|`. -/
abbrev rhoC (ξ1 ξ2 : Pt) (j : Fin 3) : ℝ := euclidDist (pos ξ1 ξ2 j) (0, 0)

/-- `λ_ij = |ξ_i - ξ_j|`. -/
abbrev lamC (ξ1 ξ2 : Pt) (i j : Fin 3) : ℝ := euclidDist (pos ξ1 ξ2 i) (pos ξ1 ξ2 j)

/-- `μ_j = min_{i ≠ j} max(ρ_j, λ_ij)`. -/
abbrev muC (ξ1 ξ2 : Pt) (j : Fin 3) : ℝ :=
  min (max (rhoC ξ1 ξ2 j) (lamC ξ1 ξ2 (j + 1) j)) (max (rhoC ξ1 ξ2 j) (lamC ξ1 ξ2 (j + 2) j))

/-- `x_i` is a nearest star point of `x_j` (ties included). -/
def NearStar (ξ1 ξ2 : Pt) (j i : Fin 3) : Prop :=
  i ≠ j ∧ ∀ l : Fin 3, l ≠ j → lamC ξ1 ξ2 i j ≤ lamC ξ1 ξ2 l j

/-- `σ_j = η/s_j + ρ_j/κ - 1 - c/(κD)` (Lemma 5.9). -/
def sigma (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) : ℝ :=
  η / shareOf j (b.cls j) + rhoC ξ1 ξ2 j / κ - 1 - c / (κ * Dsz)

/-- The partner bound `1 + (λ_ij - ρ_i)/κ - η/s_i` of the end `U_j` (Lemma 5.9). -/
def uPart (κ : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η : ℝ) (i j : Fin 3) : ℝ :=
  1 + (lamC ξ1 ξ2 i j - rhoC ξ1 ξ2 i) / κ - η / shareOf i (b.cls i)

/-- The class lower end `L_j` of a centre (not used for class `B`). -/
def lowEnd (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) (j : Fin 3) : ℝ :=
  match b.cls j with
  | .A => sigma κ c b ξ1 ξ2 η Dsz j
  | .Cl => max (sigma κ c b ξ1 ξ2 η Dsz j) (muC ξ1 ξ2 j)
  | _ => max (sigma κ c b ξ1 ξ2 η Dsz j) (rhoC ξ1 ξ2 j)

open Classical in
/-- The number of known points within distance `r` of `ξ_j` (closed). -/
def nLe (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun i => euclidDist (others ξ1 ξ2 j i) (pos ξ1 ξ2 j) ≤ r).card

open Classical in
/-- The number of known points strictly within distance `r` of `ξ_j`. -/
def nLt (ξ1 ξ2 : Pt) (j : Fin 3) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun i => euclidDist (others ξ1 ξ2 j i) (pos ξ1 ξ2 j) < r).card

/-- The open disk. -/
def odisk (p : Pt) (r : ℝ) : Set Pt := {q | euclidDist q p < r}

/-- **The conditions of Proposition 5.12 for one box at one point** `(ξ₁, ξ₂, η, D)`. -/
structure Admissible (κ c : ℝ) (b : ClaimBox) (ξ1 ξ2 : Pt) (η Dsz : ℝ) : Prop where
  centre3 : b.D.a 2 = (1, 0)
  nested : ∀ j, b.D.rLow j ≤ b.D.rUp j ∧ b.D.kUp j ≤ (b.D.kLow j : ℤ) ∧ -1 ≤ b.D.kUp j ∧
    0 < b.D.rUp j
  share_pos : ∀ j, 0 < shareOf j (b.cls j)
  partner_ok : ∀ j : Fin 3, j ≠ 2 → NearStar ξ1 ξ2 j 2 → NearStar ξ1 ξ2 2 j →
    b.cls j ≠ .M ∧ b.cls 2 ≠ .M ∧ (b.cls j = .Cl → b.cls 2 = .Cl → b.pairF j = true)
  low_ok : ∀ j, b.cls j ≠ .B →
    (b.D.rLow j ≤ 0 → lowEnd κ c b ξ1 ξ2 η Dsz j ≤ 0 ∧ b.D.kLow j = 2) ∧
    (0 < b.D.rLow j →
      cdisk (pos ξ1 ξ2 j) (lowEnd κ c b ξ1 ξ2 η Dsz j) ⊆ cdisk (b.D.a j) (b.D.rLow j) ∧
        nLe ξ1 ξ2 j (lowEnd κ c b ξ1 ξ2 η Dsz j) + b.D.kLow j ≤ 2)
  up_ok : ∀ j, b.cls j ≠ .B → ∃ H : ℝ,
    (∀ i, b.IsPartner i j → H ≤ uPart κ b ξ1 ξ2 η i j) ∧
    (b.cls j = .A → H ≤ rhoC ξ1 ξ2 j ∧ cdisk (b.D.a j) (b.D.rUp j) ⊆ odisk (pos ξ1 ξ2 j) H ∧
      2 ≤ (nLt ξ1 ξ2 j H : ℤ) + b.D.kUp j) ∧
    (b.cls j = .O → H ≤ muC ξ1 ξ2 j) ∧
    (b.cls j ≠ .A → cdisk (b.D.a j) (b.D.rUp j) ⊆ cdisk (pos ξ1 ξ2 j) H ∧
      2 ≤ (nLe ξ1 ξ2 j H : ℤ) + b.D.kUp j)
  classB_ok : ∀ j, b.cls j = .B →
    j = 2 ∧ b.D.rLow 2 = 1 ∧ b.D.rUp 2 = 1 ∧
      (∀ i : Fin 3, i ≠ 2 → lamC ξ1 ξ2 i 2 ≠ 1) ∧
      (b.D.kLow 2 : ℤ) = 2 - (nLt ξ1 ξ2 2 1 : ℤ) ∧ b.D.kUp 2 = 1 - (nLt ξ1 ξ2 2 1 : ℤ) ∧
      sigma κ c b ξ1 ξ2 η Dsz 2 < 1 ∧ (∀ i, b.IsPartner i 2 → 1 ≤ uPart κ b ξ1 ξ2 η i 2)

/-- The boxes of a point have pairwise different class vectors, and no centre uses class `M`
together with `O` or `Cl`. -/
def Exclusive (bs : List ClaimBox) : Prop :=
  (bs.map ClaimBox.cls).Nodup ∧
    ∀ j : Fin 3, (∀ b ∈ bs, b.cls j ≠ .M) ∨ (∀ b ∈ bs, b.cls j ≠ .O ∧ b.cls j ≠ .Cl)

end ClaimBox

/-- A cell `(Z₁, Z₂, level, size bin)` of Proposition 5.12 with `μ_Z ≤ |Z ∩ B(o,1)|` and a number
`Ψ` that is at most the sum over the boxes of the point of `max(0, Ψ_box)` (`MDisks.Psi`), at every
point of the cell. The fields other than `adm` are those of the phase-1 `MCell`. -/
structure ClaimCell (κ c : ℝ) where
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
    ∀ η ∈ Ioc ηlo ηhi, ∃ bs : List ClaimBox, ClaimBox.Exclusive bs ∧
      (∀ b ∈ bs, ∀ Dsz, Dlo ≤ Dsz → (∀ D' ∈ Dhi, Dsz ≤ D') →
        ClaimBox.Admissible κ c b ξ1 ξ2 η Dsz) ∧
      Ψ ≤ (bs.map fun b => b.D.Psi Dlo Dhi).sum

/-- The cell as a subset of the positions of `ξ₁`, `ξ₂`, the level and the size. -/
def ClaimCell.region {κ c : ℝ} (C : ClaimCell κ c) : Set ((Pt × Pt) × ℝ × ℝ) :=
  (sqr C.x1 C.y1 C.h ×ˢ sqr C.x2 C.y2 C.h) ×ˢ Ioc C.ηlo C.ηhi ×ˢ
    {D | C.Dlo < D ∧ ∀ D' ∈ C.Dhi, D ≤ D'}

/-- A finite family of pairwise disjoint cells of Proposition 5.12. -/
structure ClaimCells (κ c : ℝ) where
  cells : List (ClaimCell κ c)
  disj : cells.Pairwise fun C C' => Disjoint C.region C'.region

/-- `(πκ/2) ∑ μ_{Z₁} μ_{Z₂} (η_l - η_{l-1}) Ψ`, the right side of (5.7). -/
def ClaimCells.value {κ c : ℝ} (C : ClaimCells κ c) : ℝ :=
  Real.pi * κ / 2 * (C.cells.map fun D => D.μ1 * D.μ2 * (D.ηhi - D.ηlo) * D.Ψ).sum

/-- No cell: value `0` (used by the CI instance of `TSPMainSmallL2`). -/
def ClaimCells.empty (κ c : ℝ) : ClaimCells κ c where
  cells := []
  disj := List.Pairwise.nil

theorem ClaimCells.value_empty (κ c : ℝ) : (ClaimCells.empty κ c).value = 0 := by
  simp [ClaimCells.value, ClaimCells.empty]

end

end TSPConstantL2
