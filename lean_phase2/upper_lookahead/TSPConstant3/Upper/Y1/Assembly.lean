/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 2: from one strip to `E L_n / √n`.

The assembly of phase 1 (O'Keefe's coupling, Lemma 9.17 and Steps 5 and 6 of Proposition 9.16,
`TSPConstant/Upper/Spur/CouplingSpur.lean`) reads a strip bound only through the interface
`WP_U6s.StripSpurBound Q0 g`, which uses `Q0.G.h` and `Q0.w` and nothing else of the phase-1
problem `Q0` (`THEOREM_Y1_v2.md` Section 7.3).

* `RevGrids.atomGrid`: the finest cells (heights of age `w`, gaps of age `w - 1`) as one phase-1
  `StripGrid` with the strip height `h` of the schedule; its laws are the laws of the strip.
* `RevProblem.toP1`: a phase-1 problem with this grid, the window, automaton, designated index,
  extension number and thresholds of `Q` (cost `0`, no side classes); only its `h` and `w` enter.
* `eventually_le_of_stripSpurBound`: the body of phase 1's `expectedTourLength_div_sqrt_le_of_cert'`
  (lines 363 to 452 of `CouplingSpur.lean`) with the strip bound and `g ≥ 0` as hypotheses.
* `RevProblem.StripY1`: the strip proposition (Proposition Y1.11 for a deterministic horizon, in the
  form of `StripSpurBound`); `theoremY1_of_stripY1`: it implies `TheoremY1`.
-/
import TSPConstant3.Upper.Y1.Basic
import TSPConstant.Upper.Spur.CouplingSpur
import TSPConstant.Upper.Spur.StripSpur

open MeasureTheory Set Filter
open scoped ENNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

namespace RevGrids

variable (R : RevGrids)

/-- The index of the oldest height age `w`. -/
def yLast : Fin (R.w + R.Ly + 1) := Fin.last _

/-- The index of the oldest gap age `w - 1`. -/
def gLast : Fin (R.w + R.Lg) := ⟨R.w + R.Lg - 1, by have := R.w_pos; omega⟩

/-- **The atom grid**: the height cells of age `w` and the gap cells of age `w - 1` (the finest
cells of every variable, by (R1)), with the strip height `h`. -/
def atomGrid : StripGrid where
  h := R.h
  h_pos := R.h_pos
  Ng := (R.Gg R.gLast).Ng
  Ny := (R.Gy R.yLast).Ny
  Ng_pos := (R.Gg R.gLast).Ng_pos
  Ny_pos := (R.Gy R.yLast).Ny_pos
  q := (R.Gg R.gLast).q
  q_first := (R.Gg R.gLast).q_first
  q_strictMono := (R.Gg R.gLast).q_strictMono
  t := (R.Gy R.yLast).t
  t_first := (R.Gy R.yLast).t_first
  t_last := by rw [(R.Gy R.yLast).t_last, R.hy]
  t_strictMono := (R.Gy R.yLast).t_strictMono

end RevGrids

namespace RevProblem

variable (Q : RevProblem)

/-- The spur parameters of `toP1` on the atom grid (no side classes). -/
def toP1Params : SpurParams Q.R.atomGrid Q.R.w where
  d := Q.P.d
  d_pos := Q.P.d_pos
  d_le := Q.P.d_le
  E := Q.P.E
  E_lt := Q.P.E_lt
  ke := 0
  ke_le := Nat.zero_le _
  Nθ := Q.P.Nθ
  θ := Q.P.θ
  θ_pos := Q.P.θ_pos
  θ_strictMono := Q.P.θ_strictMono

/-- The phase-1 problem whose strip interface the proof fills: the atom grid, the window, the
automaton and the designated index of `Q`. -/
def toP1 : SpurProblem where
  G := Q.R.atomGrid
  w := Q.R.w
  w_pos := Q.R.w_pos
  A := Q.A
  P := Q.toP1Params
  sound := Q.sound
  cost := fun _ _ _ _ => 0

theorem toP1_h : Q.toP1.G.h = Q.R.h := rfl

theorem toP1_w : Q.toP1.w = Q.R.w := rfl

end RevProblem

open WP_U6d in
/-- **From a strip bound to `E L_n / √n`**: the proof of phase 1's
`expectedTourLength_div_sqrt_le_of_cert'` (`Spur/CouplingSpur.lean`) with the strip bound `B` and
`g ≥ 0` as hypotheses. -/
theorem eventually_le_of_stripSpurBound (Q : SpurProblem) {g : ℝ}
    (B : WP_U6s.StripSpurBound Q g) (hg : 0 ≤ g) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ g + ε := by
  intro ε hε
  have hh : 0 < Q.G.h := Q.G.h_pos
  obtain ⟨ε', hε'0, hε'1, hε'2⟩ :=
    exists_eps (K := g + ((Q.w : ℝ) + 2) / Q.G.h) (by positivity) hε
  obtain ⟨a, ha_def⟩ : ∃ a : ℝ, a = (1 + ε') * g + ((Q.w : ℝ) + 2) * ε' / Q.G.h := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b : ℝ, b = ((Q.w : ℝ) + 2) / (Q.G.h * Real.sqrt Q.G.h) := ⟨_, rfl⟩
  obtain ⟨c₀, hc_def⟩ : ∃ c₀ : ℝ, c₀ = g / Q.G.h + B.C / Q.G.h +
      16 * B.L / (ε' ^ 4 * Q.G.h ^ 2) + ((Q.w : ℝ) + 2) * (1 + 4 / ε' ^ 2) / Q.G.h ^ 2 +
      ((Q.w : ℝ) - 1) + 2 * (1 + Q.G.h ^ 2) + 4 := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by
    rw [ha_def]
    positivity
  have hb0 : 0 ≤ b := by
    rw [hb_def]
    positivity
  have ha : 4 * a ≤ 4 * g + ε := by
    have e : a = g + ε' * (g + ((Q.w : ℝ) + 2) / Q.G.h) := by
      rw [ha_def]
      ring
    rw [e]
    linarith
  filter_upwards [eventually_le_sqrt 1, eventually_le_sqrt ((2 * Q.G.h + 2) ^ 2),
    eventually_le_sqrt (1 / Q.G.h), eventually_le_sqrt (2 * ((Q.w : ℝ) - 1) / (ε' * Q.G.h)),
    eventually_le_sqrt (2 / Q.G.h ^ 2),
    eventually_le_sqrt ((8 * (a * Q.G.h + b * Real.sqrt 2) / (3 * ε)) ^ 2),
    eventually_le_sqrt (8 * (2 * a * Q.G.h + c₀ + (g + ε) / Q.G.h ^ 2) / (3 * ε))]
    with n hS1 hS2 hS3 hS4 hS5 hS7 hS8
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = Real.sqrt n := ⟨_, rfl⟩
  rw [← hS] at hS1 hS2 hS3 hS4 hS5 hS7 hS8 ⊢
  have hS0 : 0 < S := by linarith
  have hSn : S ^ 2 = n := by
    rw [hS]
    exact Real.sq_sqrt (Nat.cast_nonneg n)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt S := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact Real.sqrt_nonneg S
  have hss : s ^ 2 = S := by
    rw [hs]
    exact Real.sq_sqrt hS0.le
  have hs1 : 1 ≤ s := by
    rw [hs, Real.le_sqrt (by norm_num) hS0.le]
    linarith
  have hs2 : 2 * Q.G.h + 2 ≤ s := by
    rw [hs, Real.le_sqrt (by positivity) hS0.le]
    exact hS2
  have hs7 : 8 * (a * Q.G.h + b * Real.sqrt 2) ≤ 3 * ε * s := by
    have e : 8 * (a * Q.G.h + b * Real.sqrt 2) / (3 * ε) ≤ s := by
      rw [hs, Real.le_sqrt (by positivity) hS0.le]
      exact hS7
    rw [div_le_iff₀ (by positivity)] at e
    linarith
  have hS8' : 8 * (2 * a * Q.G.h + c₀ + (g + ε) / Q.G.h ^ 2) ≤ 3 * ε * S := by
    rw [div_le_iff₀ (by positivity)] at hS8
    linarith
  obtain ⟨M, hM2, hT_lo, hT_hi⟩ := exists_strips hh hS0 hs1
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = M * Q.G.h := ⟨_, rfl⟩
  rw [← hT] at hT_lo hT_hi
  have hhs : 0 ≤ Q.G.h * s := mul_nonneg hh.le hs0
  have hT2 : T ≤ 2 * S := by
    have e := mul_le_mul_of_nonneg_right hs2 hs0
    linarith
  have hST : S ≤ T := by linarith
  have hμ1 : 1 ≤ Q.G.h * T := by
    have e1 := (div_le_iff₀ hh).mp hS3
    have e2 := mul_le_mul_of_nonneg_left hST hh.le
    linarith
  have hμw : 2 * ((Q.w : ℝ) - 1) ≤ ε' * (Q.G.h * T) := by
    have e1 := (div_le_iff₀ (mul_pos hε'0 hh)).mp hS4
    have e2 := mul_le_mul_of_nonneg_left hST (mul_pos hε'0 hh).le
    linarith
  have hstep := step_bound Q B hg hM2 hε'0 hε'1 (by rw [← hT]; exact hμ1)
    (by rw [← hT]; exact hμw) ha_def hb_def hc_def n ⌈2 * T ^ 2⌉₊
  rw [← hT] at hstep
  have hwt := weight_ge (M := M) (n := n) (R := ⌈2 * T ^ 2⌉₊) hh hS1 hss hs1 hSn hT hT_lo hT2
    (Nat.le_ceil _) ((div_le_iff₀ (pow_pos hh 2)).mp hS5)
  have hu : Real.sqrt T ≤ Real.sqrt 2 * s := by
    rw [hs, ← Real.sqrt_mul (by norm_num)]
    exact Real.sqrt_le_sqrt hT2
  rw [div_le_iff₀ hS0]
  exact final_le ha0 hb0 (by linarith) ha hs0 hss hS0 hT_hi hu hwt.1 hwt.2 hstep hs7 hS8'

namespace RevProblem

variable (Q : RevProblem)

/-- **The strip proposition** (Proposition Y1.11 for a deterministic horizon, in the form of the
phase-1 interface): under (E) and (Y1) at every decision state, the rule of the minimising choices
and threshold indices on a strip with two independent neighbours has the properties of
`StripSpurBound` (step costs, paths with spurs, expected cost of `m` steps at most `m g + C`). -/
def StripY1 : Prop :=
  Q.IsCellEdgeBound → ∀ (V : Q.State → ℝ) (g : ℝ), (∀ s, Q.certOpY V s ≤ V s + g) →
    Nonempty (WP_U6s.StripSpurBound Q.toP1 g)

/-- **Theorem Y1 (b) from the strip proposition**: the assembly of phase 1 with `g ≥ 0`. -/
theorem theoremY1_of_stripY1 (h : Q.StripY1) : Q.TheoremY1 := by
  intro hcost V g hcert
  obtain ⟨B⟩ := h hcost V g hcert
  exact eventually_le_of_stripSpurBound Q.toP1 B (Q.g_nonneg hcost V hcert)

end RevProblem

end

end TSPConstant3
