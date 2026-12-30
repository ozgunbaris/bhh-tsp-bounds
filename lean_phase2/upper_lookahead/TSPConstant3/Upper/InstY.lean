/-
Lookahead package (task B1, 16 December 2026): the problems of the instances and the bridges.
`lookY` is the S1 problem of the 6 x 10 run (lean2's `u2Problem` with two lookahead cells, two fine
cells of the leaving height and the sub-grids of the finer cost bound), `look3x4` that of the CI
instance (lean2's `TSPMain2.problem3x4U2` likewise); `representsY_Y`, `representsY_3x4` tie them to
the checker instances `instY`, `inst3x4Y`.

* `heightSet_subset_of_nat`: a cell of an equal grid of `N1` cells lies in a cell of an equal grid of
  `N2` cells of the same height when `y N1 ≤ x N2` and `(x + 1) N2 ≤ (y + 1) N1` (refinement fields
  `refL`, `refF`).
* `eqSub_equal`: phase-1 `EqSub` for `equalSubGrid` (the conversion `subEdgeSurv_eq` of phase-1
  `eqSub_of`).
* `finerPair k`: the sub-class pair `(m_k, T_k)` of span `k`, `finerSubs.getD (k - 1) (6, 16)`, which
  is `instY.subAt k` and `inst3x4Y.subAt k` definitionally; every `m_k` is positive and even.
-/
import TSPConstant3.Upper.YSound
import TSPConstant3.Upper.CellBound
import TSPConstant2.Upper.InstU2
import TSPMainSmall2.Upper
import TSPCheck3.Upper.InstY

open MeasureTheory Set Real

namespace TSPConstant3

open TSPConstant TSPConstant2 TSPCheck.Upper TSPCheck2.Upper TSPCheck3.Upper

noncomputable section

/-! ## Facts about equal grids -/

/-- A cell `x` of an equal grid of `N1` cells lies in the cell `y` of an equal grid of `N2` cells of
the same height `H` when `y N1 ≤ x N2` and `(x + 1) N2 ≤ (y + 1) N1`. -/
theorem heightSet_subset_of_nat {G1 G2 : StripGrid} {H : ℝ} (hH : 0 < H) {N1 N2 : ℕ}
    (hN1 : 0 < N1) (hN2 : 0 < N2)
    (ht1 : ∀ b : Fin (G1.Ny + 1), G1.t b = ((b : ℕ) : ℝ) * H / N1)
    (ht2 : ∀ b : Fin (G2.Ny + 1), G2.t b = ((b : ℕ) : ℝ) * H / N2)
    {x : Fin G1.Ny} {y : Fin G2.Ny} (h1 : y.val * N1 ≤ x.val * N2)
    (h2 : (x.val + 1) * N2 ≤ (y.val + 1) * N1) :
    G1.heightSet x ⊆ G2.heightSet y := by
  intro z hz
  simp only [StripGrid.heightSet, Set.mem_Ico, ht1, ht2, Fin.val_castSucc, Fin.val_succ] at hz ⊢
  obtain ⟨ha, hb⟩ := hz
  have hN1' : (0 : ℝ) < N1 := by exact_mod_cast hN1
  have hN2' : (0 : ℝ) < N2 := by exact_mod_cast hN2
  have h1' : (y.val : ℝ) * N1 ≤ x.val * N2 := by exact_mod_cast h1
  have h2' : ((x.val : ℝ) + 1) * N2 ≤ ((y.val : ℝ) + 1) * N1 := by exact_mod_cast h2
  have m1 := mul_le_mul_of_nonneg_right h1' hH.le
  have m2 := mul_le_mul_of_nonneg_right h2' hH.le
  push_cast at hb ⊢
  constructor
  · refine le_trans ?_ ha
    rw [div_le_div_iff₀ hN2' hN1']
    nlinarith
  · refine lt_of_lt_of_le hb ?_
    rw [div_le_div_iff₀ hN1' hN2']
    nlinarith

/-- Phase-1 `EqSub` for the sub-classes `equalSubGrid` of an instance with the same `Ng`, `m`, `T`
(the conversion of phase-1 `eqSub_of` from `subEdgeSurv` to `survNum / survDen`). -/
theorem eqSub_equal (P : UInst) {h : ℝ} (hh : 0 < h) (Ng Ny : ℕ) (hNg : 0 < Ng) (hNy : 0 < Ny)
    (m T : ℕ) (hm : 0 < m) (hNg' : Ng = P.Ng) (hm' : m = P.m) (hT' : T = P.T) :
    WP_U5.EqSub P (equalSubGrid h hh Ng Ny hNg hNy m T hm) := by
  subst hNg' hm' hT'
  refine ⟨rfl, fun _ => rfl, fun a i => ?_⟩
  have ha : (a : ℕ) < P.Ng := a.isLt
  have hi : (i : ℕ) < nSubOf P.Ng P.m P.T a := i.isLt
  show {x : ℝ | 0 ≤ x ∧ subEdgeSurv P.Ng P.m P.T a (i.val + 1) < Real.exp (-(h * x)) ∧
      Real.exp (-(h * x)) ≤ subEdgeSurv P.Ng P.m P.T a i.val} =
    {x : ℝ | 0 ≤ x ∧ (survNum P.Ng P.m P.T a (i.val + 1) : ℝ) / survDen P.Ng P.m P.T a <
        Real.exp (-(h * x)) ∧
      Real.exp (-(h * x)) ≤ (survNum P.Ng P.m P.T a i.val : ℝ) / survDen P.Ng P.m P.T a}
  rw [WP_U5.subEdgeSurv_eq hm ha hi, WP_U5.subEdgeSurv_eq hm ha hi.le]

/-! ## The sub-class pairs of the finer cost bound -/

/-- The sub-class pair `(m_k, T_k)` of span `k` (`finerSubs`, the pair (6, 16) of U2 outside the
list). -/
def finerPair (k : ℕ) : ℕ × ℕ := finerSubs.getD (k - 1) (6, 16)

theorem finerPair_mem (k : ℕ) : finerPair k ∈ (6, 16) :: finerSubs := by
  unfold finerPair
  rw [List.getD_eq_getElem?_getD]
  cases h : finerSubs[k - 1]? with
  | none => exact List.mem_cons_self
  | some x => exact List.mem_cons_of_mem _ (List.mem_of_getElem? h)

theorem finerPair_pos (k : ℕ) : 0 < (finerPair k).1 :=
  (by decide : ∀ x ∈ (6, 16) :: finerSubs, 0 < x.1) _ (finerPair_mem k)

theorem finerPair_even (k : ℕ) : 2 ∣ (finerPair k).1 :=
  (by decide : ∀ x ∈ (6, 16) :: finerSubs, 2 ∣ x.1) _ (finerPair_mem k)

/-! ## The 6 x 10 run -/

/-- The S1 problem of the 6 x 10 run. -/
def lookY : LookData where
  Q0 := u2Problem
  nLY := 2
  r := 2
  nLY_pos := by norm_num
  r_pos := by norm_num
  sub k := equalSubGrid hU2 hU2_pos 6 10 (by norm_num) (by norm_num) (finerPair k).1
    (finerPair k).2 (finerPair_pos k)
  w3 := by show 3 ≤ 5; norm_num
  d2 := rfl
  refL := by
    intro b
    have hb : b.val < 10 := b.isLt
    refine ⟨⟨b.val / 5, by omega⟩, ?_⟩
    refine heightSet_subset_of_nat hU2_pos (N1 := 10) (N2 := 2) (by norm_num) (by norm_num)
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · show b.val / 5 * 10 ≤ b.val * 2
      omega
    · show (b.val + 1) * 2 ≤ (b.val / 5 + 1) * 10
      omega
  refF := by
    intro b
    have hb : b.val < 2 * 10 := b.isLt
    refine ⟨⟨b.val / 2, by show b.val / 2 < 10; omega⟩, ?_⟩
    refine heightSet_subset_of_nat hU2_pos (N1 := 2 * 10) (N2 := 10) (by norm_num) (by norm_num)
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · show b.val / 2 * (2 * 10) ≤ b.val * 10
      omega
    · show (b.val + 1) * 10 ≤ (b.val / 2 + 1) * (2 * 10)
      omega

theorem representsY_Y : RepresentsY instY lookY where
  base := represents_U2
  nLY_eq := rfl
  r_eq := rfl
  sub_eq k _ _ := eqSub_equal (instY.spanP k) hU2_pos 6 10 (by norm_num) (by norm_num)
    (finerPair k).1 (finerPair k).2 (finerPair_pos k) rfl rfl rfl

theorem dvd_Y : ∀ k, lookY.r ∣ (lookY.sub k).m := fun k => finerPair_even k

/-! ## The CI instance 3 x 4 -/

/-- The S1 problem of the CI instance 3 x 4. -/
def look3x4 : LookData where
  Q0 := TSPMain2.problem3x4U2
  nLY := 2
  r := 2
  nLY_pos := by norm_num
  r_pos := by norm_num
  sub k := equalSubGrid hU2 hU2_pos 3 4 (by norm_num) (by norm_num) (finerPair k).1
    (finerPair k).2 (finerPair_pos k)
  w3 := by show 3 ≤ 5; norm_num
  d2 := rfl
  refL := by
    intro b
    have hb : b.val < 4 := b.isLt
    refine ⟨⟨b.val / 2, by omega⟩, ?_⟩
    refine heightSet_subset_of_nat hU2_pos (N1 := 4) (N2 := 2) (by norm_num) (by norm_num)
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · show b.val / 2 * 4 ≤ b.val * 2
      omega
    · show (b.val + 1) * 2 ≤ (b.val / 2 + 1) * 4
      omega
  refF := by
    intro b
    have hb : b.val < 2 * 4 := b.isLt
    refine ⟨⟨b.val / 2, by show b.val / 2 < 4; omega⟩, ?_⟩
    refine heightSet_subset_of_nat hU2_pos (N1 := 2 * 4) (N2 := 4) (by norm_num) (by norm_num)
      (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · show b.val / 2 * (2 * 4) ≤ b.val * 4
      omega
    · show (b.val + 1) * 4 ≤ (b.val / 2 + 1) * (2 * 4)
      omega

theorem representsY_3x4 : RepresentsY inst3x4Y look3x4 where
  base := TSPMain2.represents_3x4U2
  nLY_eq := rfl
  r_eq := rfl
  sub_eq k _ _ := eqSub_equal (inst3x4Y.spanP k) hU2_pos 3 4 (by norm_num) (by norm_num)
    (finerPair k).1 (finerPair k).2 (finerPair_pos k) rfl rfl rfl

theorem dvd_3x4 : ∀ k, look3x4.r ∣ (look3x4.sub k).m := fun k => finerPair_even k

end

end TSPConstant3
