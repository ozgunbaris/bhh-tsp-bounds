/-
Lookahead package (task B1, 16 December 2026): the S1 family as problems of Theorem Y1.

A problem of the family is given by `LookData`: a phase-1 problem `Q0` (class grid `G`, window `w`,
frontier automaton, spur parameters with `d = 2`; its cost field is not used), the number `nLY` of
lookahead cells of the next height, the number `r` of fine cells per class of the leaving height,
one phase-1 sub-grid `sub k` per span `k` for the cost bound, and the refinement condition (R1) for
the two extra partitions. `LookData.toRev` is the `RevProblem` of the schedule:

* heights: index 0 (age -1) the equal grid of `nLY` cells, indices 1 to `w` (ages 0 to `w - 1`) the
  classes of `G`, index `w + 1` (age `w`) the equal grid of `r Ny` cells; gaps: the classes of `G` at
  every age (`Ly = 1`, `Lg = 0`);
* spur parameters: `d = 2`, the extension number, thresholds of `Q0`, the bands `[0, t_ke)` and
  `[t_{Ny - ke}, h)` of the `ke` side classes;
* cost: for an edge `(i, j)` with `j < w` the phase-1 `kappaBar` of the sub-grid of span `j - i` at the
  class cells; for an edge `(i, w)` to the leaving point `kappaBarF`, the same Jensen sum with the
  height of the leaving end cut into the `m / r` sub-intervals of its fine cell.

`kappaBarF` is Lemma Y1.9 of `THEOREM_Y1_v2.md` with these sub-cells; `IsCellEdgeBound` for it is
the job of a later file. The checker side reads the cells of a decision configuration through their
indices (`cellNat`), which the definitions below take modulo the cell count, so that they are total
on every index without a cast.
-/
import TSPConstant3.Upper.Statements
import TSPConstant.Upper.Final

open MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

/-! ## The Jensen sum of an edge to a fine cell -/

/-- The equal grid of `n` height cells with the gap classes of `G` (`equalStripGrid` with the strip
height and gap count of `G`). -/
def eqGridOf (G : StripGrid) (n : ℕ) (hn : 0 < n) : StripGrid :=
  equalStripGrid G.h G.h_pos G.Ng n G.Ng_pos hn

/-- The class of the fine cell `b''` (`r` fine cells per class). -/
def fineClass {G : StripGrid} (r : ℕ) (b'' : Fin (r * G.Ny)) : Fin G.Ny :=
  ⟨b''.val / r, Nat.div_lt_of_lt_mul b''.isLt⟩

/-- The height sub-interval of the class of `b''` that is sub-interval `v` of the fine cell `b''`
(the fine cell `b'' mod r` of its class holds the sub-intervals `(b'' mod r) (m / r) + v`). -/
def fineSub {G : StripGrid} (S : SubGrid G) (r : ℕ) (b'' : Fin (r * G.Ny)) (v : Fin (S.m / r)) :
    Fin S.m :=
  ⟨(b''.val % r) * (S.m / r) + v.val, by
    have hv := v.isLt
    rcases Nat.eq_zero_or_pos r with hr | hr
    · have : S.m / r = 0 := by rw [hr, Nat.div_zero]
      omega
    · have h1 : b''.val % r + 1 ≤ r := Nat.mod_lt _ hr
      have h2 : (b''.val % r + 1) * (S.m / r) ≤ r * (S.m / r) := Nat.mul_le_mul_right _ h1
      have h3 : r * (S.m / r) ≤ S.m := Nat.mul_div_le S.m r
      nlinarith⟩

/-- **The Jensen sum of an edge from a height class to a fine cell** (Lemma Y1.9 with the
sub-classes of `S` for the gaps, the `m` height sub-intervals of the class `b` and the `m / r`
height sub-intervals of the fine cell `b''`). -/
def kappaBarF {G : StripGrid} (S : SubGrid G) (r : ℕ) :
    (k : ℕ) → (Fin k → Fin G.Ng) → Fin G.Ny → Fin (r * G.Ny) → ℝ := fun k gs b b'' =>
  ∑ i : (l : Fin k) → Fin (S.nSub (gs l)), ∑ u : Fin S.m, ∑ v : Fin (S.m / r),
    (∏ l, S.omega (gs l) (i l)) / ((S.m : ℝ) * ((S.m / r : ℕ) : ℝ)) *
      Real.sqrt ((∑ l, S.subMean (gs l) (i l)) ^ 2 + ∑ l, S.subVar (gs l) (i l) +
        (S.hSubMid b u - S.hSubMid (fineClass r b'') (fineSub S r b'' v)) ^ 2 + S.hSubVar b +
          S.hSubVar (fineClass r b''))

/-! ## The data of a problem of the S1 family -/

/-- The data of a problem of the S1 family (see the header). -/
structure LookData where
  Q0 : SpurProblem
  nLY : ℕ
  r : ℕ
  nLY_pos : 0 < nLY
  r_pos : 0 < r
  sub : ℕ → SubGrid Q0.G
  w3 : 3 ≤ Q0.w
  d2 : Q0.P.d = 2
  /-- (R1): every class lies in one lookahead cell. -/
  refL : ∀ b : Fin Q0.G.Ny, ∃ l : Fin nLY,
    Q0.G.heightSet b ⊆ (eqGridOf Q0.G nLY nLY_pos).heightSet l
  /-- (R1): every fine cell lies in one class. -/
  refF : ∀ b'' : Fin (r * Q0.G.Ny), ∃ y : Fin Q0.G.Ny,
    (eqGridOf Q0.G (r * Q0.G.Ny) (Nat.mul_pos r_pos Q0.G.Ny_pos)).heightSet b'' ⊆ Q0.G.heightSet y

namespace LookData

variable (D : LookData)

/-- The lookahead grid (`nLY` equal cells). -/
def GLook : StripGrid := eqGridOf D.Q0.G D.nLY D.nLY_pos

/-- The fine grid of the leaving height (`r Ny` equal cells). -/
def GFine : StripGrid := eqGridOf D.Q0.G (D.r * D.Q0.G.Ny) (Nat.mul_pos D.r_pos D.Q0.G.Ny_pos)

/-- The height grid of the index `i` (age `i - 1`). -/
def Gy (i : Fin (D.Q0.w + 1 + 1)) : StripGrid :=
  if i.val = 0 then D.GLook else if i.val = D.Q0.w + 1 then D.GFine else D.Q0.G

theorem Gy_zero (i : Fin (D.Q0.w + 1 + 1)) (h : i.val = 0) : D.Gy i = D.GLook := by
  unfold Gy; rw [if_pos h]

theorem Gy_last (i : Fin (D.Q0.w + 1 + 1)) (h : i.val = D.Q0.w + 1) : D.Gy i = D.GFine := by
  unfold Gy; rw [if_neg (by omega), if_pos h]

theorem Gy_mid (i : Fin (D.Q0.w + 1 + 1)) (h1 : 1 ≤ i.val) (h2 : i.val ≤ D.Q0.w) :
    D.Gy i = D.Q0.G := by
  unfold Gy; rw [if_neg (by omega), if_neg (by omega)]

/-- The schedule of the family. -/
def grids : RevGrids where
  h := D.Q0.G.h
  h_pos := D.Q0.G.h_pos
  w := D.Q0.w
  w_pos := by have := D.w3; omega
  Ly := 1
  Lg := 0
  Gy := D.Gy
  Gg := fun _ => D.Q0.G
  hy := by intro i; unfold Gy; split_ifs <;> rfl
  hg := fun _ => rfl
  refY := by
    intro i
    have hw := D.w3
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [D.Gy_mid i.succ (by simp) (by simp; omega), D.Gy_zero i.castSucc (by simpa using h0)]
      exact D.refL
    · by_cases hl : i.val = D.Q0.w
      · rw [D.Gy_last i.succ (by simp [hl]), D.Gy_mid i.castSucc (by simp; omega) (by simp; omega)]
        exact D.refF
      · rw [D.Gy_mid i.succ (by simp) (by simp; omega),
          D.Gy_mid i.castSucc (by simp; omega) (by simp; omega)]
        exact fun b' => ⟨b', subset_rfl⟩
  refG := fun _ _ a' => ⟨a', subset_rfl⟩

theorem ke_le : D.Q0.P.ke ≤ D.Q0.G.Ny := by have := D.Q0.P.ke_le; omega

/-- The lower end of the upper band, `t_{Ny - ke}`. -/
def tHi : ℝ := D.Q0.G.t ⟨D.Q0.G.Ny - D.Q0.P.ke, by omega⟩

/-- The lower band end `t_ke`. -/
def tLo : ℝ := D.Q0.G.t ⟨D.Q0.P.ke, by have := D.ke_le; omega⟩

theorem t_nonneg (b : Fin (D.Q0.G.Ny + 1)) : 0 ≤ D.Q0.G.t b := by
  rw [← D.Q0.G.t_first]; exact D.Q0.G.t_strictMono.monotone (Fin.zero_le b)

theorem t_le_h (b : Fin (D.Q0.G.Ny + 1)) : D.Q0.G.t b ≤ D.Q0.G.h := by
  rw [← D.Q0.G.t_last]; exact D.Q0.G.t_strictMono.monotone (Fin.le_last b)

theorem tLo_le_tHi : D.tLo ≤ D.tHi := by
  unfold tLo tHi
  have := D.Q0.P.ke_le
  exact D.Q0.G.t_strictMono.monotone (by simp only [Fin.mk_le_mk]; omega)

/-- A class lies in the lower band `[0, t_ke)` or is disjoint from it. -/
theorem class_band_lo (b : Fin D.Q0.G.Ny) :
    D.Q0.G.heightSet b ⊆ Ico 0 D.tLo ∨ Disjoint (D.Q0.G.heightSet b) (Ico 0 D.tLo) := by
  unfold StripGrid.heightSet tLo
  by_cases hb : b.val < D.Q0.P.ke
  · left
    intro x hx
    refine ⟨le_trans (D.t_nonneg _) hx.1, lt_of_lt_of_le hx.2 ?_⟩
    exact D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega)
  · right
    rw [Set.disjoint_left]
    intro x hx hx'
    have : D.Q0.G.t ⟨D.Q0.P.ke, by have := D.ke_le; omega⟩ ≤ D.Q0.G.t b.castSucc :=
      D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega)
    exact absurd (lt_of_lt_of_le hx'.2 (le_trans this hx.1)) (lt_irrefl _)

/-- A class lies in the upper band `[t_{Ny - ke}, h)` or is disjoint from it. -/
theorem class_band_hi (b : Fin D.Q0.G.Ny) :
    D.Q0.G.heightSet b ⊆ Ico D.tHi D.Q0.G.h ∨ Disjoint (D.Q0.G.heightSet b) (Ico D.tHi D.Q0.G.h) := by
  unfold StripGrid.heightSet tHi
  by_cases hb : D.Q0.G.Ny ≤ b.val + D.Q0.P.ke
  · left
    intro x hx
    refine ⟨le_trans (D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_castSucc]; omega)) hx.1,
      lt_of_lt_of_le hx.2 (D.t_le_h _)⟩
  · right
    rw [Set.disjoint_left]
    intro x hx hx'
    have : D.Q0.G.t b.succ ≤ D.Q0.G.t ⟨D.Q0.G.Ny - D.Q0.P.ke, by omega⟩ :=
      D.Q0.G.t_strictMono.monotone (by simp only [Fin.le_def, Fin.val_succ]; omega)
    exact absurd (lt_of_lt_of_le hx.2 (le_trans this hx'.1)) (lt_irrefl _)

/-- The spur parameters of the family: `d = 2`, the extension number and thresholds of `Q0`, the
bands of the `ke` side classes. -/
def params : RevSpurParams D.grids where
  d := 2
  d_pos := by norm_num
  d_le := by have := D.w3; show 2 ≤ D.Q0.w; omega
  E := D.Q0.P.E
  E_lt := by have := D.Q0.P.E_lt; rw [D.d2] at this; exact this
  bLo := D.tLo
  bHi := D.Q0.G.h - D.tHi
  bLo_nonneg := D.t_nonneg _
  bHi_nonneg := by have := D.t_le_h ⟨D.Q0.G.Ny - D.Q0.P.ke, by omega⟩; unfold tHi; linarith
  b_le := by have := D.tLo_le_tHi; show D.tLo + (D.Q0.G.h - D.tHi) ≤ D.Q0.G.h; linarith
  bands_cells := by
    have hw := D.w3
    show ∀ b : Fin (D.Gy ⟨1 + 2, by omega⟩).Ny,
      ((D.Gy ⟨1 + 2, _⟩).heightSet b ⊆ Ico 0 D.tLo ∨
        Disjoint ((D.Gy ⟨1 + 2, _⟩).heightSet b) (Ico 0 D.tLo)) ∧
      ((D.Gy ⟨1 + 2, _⟩).heightSet b ⊆ Ico (D.Q0.G.h - (D.Q0.G.h - D.tHi)) D.Q0.G.h ∨
        Disjoint ((D.Gy ⟨1 + 2, _⟩).heightSet b) (Ico (D.Q0.G.h - (D.Q0.G.h - D.tHi)) D.Q0.G.h))
    rw [D.Gy_mid ⟨1 + 2, by omega⟩ (by simp) (by simp; omega), sub_sub_cancel]
    exact fun b => ⟨D.class_band_lo b, D.class_band_hi b⟩
  Nθ := D.Q0.P.Nθ
  θ := D.Q0.P.θ
  θ_pos := D.Q0.P.θ_pos
  θ_strictMono := D.Q0.P.θ_strictMono

/-- The index of a cell modulo `n` (total; the identity on the cells of a grid of `n` cells). -/
def cellMod {N : ℕ} (n : ℕ) (hn : 0 < n) (x : Fin N) : Fin n := ⟨x.val % n, Nat.mod_lt _ hn⟩

/-- **The cost table of the family**: `kappaBar` of the span's sub-grid between two classes, and
`kappaBarF` for the edges to the leaving point. -/
def cost (e : Edge D.Q0.w) (κ : D.grids.DConf) : ℝ :=
  let i := e.1.1.val
  let j := e.1.2.val
  have hij : i < j := e.2
  have hj : j ≤ D.Q0.w := Nat.lt_succ_iff.mp e.1.2.isLt
  have hgw : D.grids.w = D.Q0.w := rfl
  let gs : Fin (j - i) → Fin D.Q0.G.Ng := fun l => κ.2 (D.grids.gIdx (i + l) (by have := l.isLt; omega))
  let b : Fin D.Q0.G.Ny :=
    cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx i (by omega)))
  if j < D.Q0.w then
    kappaBar (D.sub (j - i)) (j - i) gs b
      (cellMod D.Q0.G.Ny D.Q0.G.Ny_pos (κ.1 (D.grids.yIdx j hj)))
  else
    kappaBarF (D.sub (j - i)) D.r (j - i) gs b
      (cellMod (D.r * D.Q0.G.Ny) (Nat.mul_pos D.r_pos D.Q0.G.Ny_pos) (κ.1 (D.grids.yIdx j hj)))

/-- **The problem of Theorem Y1** of the family. -/
def toRev : RevProblem where
  R := D.grids
  A := D.Q0.A
  P := D.params
  sound := by have := D.Q0.sound; rw [D.d2] at this; exact this
  cost := D.cost

end LookData

end

end TSPConstant3
