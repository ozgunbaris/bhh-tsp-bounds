/-
Phase-2 library, task L2 (8 December 2026): the problem of the U2 bound and the bridge from the
checker instance `TSPCheck2.Upper.instU2` to it.

* `hU2`, `hU2_pos`, `u2Grid`, `u2Sub`, `u2Params`, `u2Problem`: copies of the phase-1
  `hFinal`, `WP_U2.hFinal_pos`, `finalGrid`, `finalSub`, `finalParams`, `finalProblem`
  (`TSPConstant/Upper/Final.lean:262-301` and `TSPConstant/Upper/Statements.lean:409`) with
  `h = 5159521548050053 / 2^51` (the double nearest `√5.25`), `6 × 10` classes and the sub-classes
  `m = 6`, `T = 16`. The thresholds are the phase-1 `θFinal j = 1/10 + j/100`.
* `represents_U2`: `instU2` describes `u2Problem`, from the phase-1 bridge `represents_equal`, in
  the form of `represents_08489` (`TSPConstant/Upper/Spur/TablesSound.lean:297-302`).
* `expectedTourLength_le_U2_of_certifyU2`, `upper_U2_of_certifyU2`, `limit_le_U2_of_certifyU2`:
  for every layout, a passed `certifyU2 instU2 lay sweeps tasks gNum` gives
  `E L_n / √n ≤ gNum / 10^8 + ε` for all large `n`, `β ≤ gNum / 10^8` for every BHH constant `β`,
  and `L ≤ gNum / 10^8` for every limit `L` of `E L_n / √n`.

Parameters of the Python run of 8 December 2026 (log
`../results_cluster/bhh-u2-6x10_c4a4472f_stdout.txt`): `rule=late w=5 h=2.29128784747792 Ng=6
Ny=10 ggrid=eq ygrid=eq sub=6 tail=16 spos=2 emax=1 ke=2 c0=0.1 step=0.01 K=256`. The
correspondence is `w = 5` and the automaton `lateAut5` (Python `build('late', 5, spos=2)`, as in
phase 1); `h`; `Ng`, `Ny` with classes of equal probability and equal width (`ggrid=eq`,
`ygrid=eq`, the form of `equalStripGrid`); `m = sub`, `T = tail` (the sub-class survival values of
`equalSubGrid` are those of `ub_classes.make_classes`); `d = spos = 2`; `E = emax = 1`;
`k_e = ke = 2`; `N_θ = K = 256` and `θ_j = c0 + j step = 1/10 + j/100` for `j = 1, …, 256`.
-/
import TSPConstant2.Upper.U2Sound
import TSPCheck2.Upper.InstU2

open MeasureTheory Set Real Filter

namespace TSPConstant2

open TSPConstant TSPCheck.Upper TSPCheck2.Upper

noncomputable section

/-- The strip height of U2: `5159521548050053 / 2^51 = 2.29128784747792…`, the double nearest
`√5.25` (Python `h = math.sqrt(5.25)`). -/
def hU2 : ℝ := 5159521548050053 / 2 ^ 51

/-- `h > 0` for the strip height of U2. -/
lemma hU2_pos : 0 < hU2 := by unfold hU2; positivity

/-- The classes of U2: `h = hU2`, 6 gap classes of equal probability and 10 height classes of
equal width. -/
def u2Grid : StripGrid := equalStripGrid hU2 hU2_pos 6 10 (by norm_num) (by norm_num)

/-- The sub-classes of U2: `m = 6` and `T = 16`. -/
def u2Sub : SubGrid u2Grid :=
  equalSubGrid hU2 hU2_pos 6 10 (by norm_num) (by norm_num) 6 16 (by norm_num)

/-- The spur parameters of U2: `d = 2`, `E = 1`, `k_e = 2` and the `N_θ = 256` thresholds
`θ_j = θFinal j = 1/10 + j/100`. -/
def u2Params : SpurParams u2Grid 5 where
  d := 2
  d_pos := by norm_num
  d_le := by norm_num
  E := 1
  E_lt := by norm_num
  ke := 2
  ke_le := by decide
  Nθ := 256
  θ := θFinal
  θ_pos := by unfold θFinal; norm_num
  θ_strictMono := by
    intro a _ b _ hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    unfold θFinal
    linarith

/-- The problem of the U2 bound: `w = 5`, `h = hU2`, the grid `6 × 10`, `m = 6`, `T = 16`, `d = 2`,
`E = 1`, `k_e = 2`, `θ_j = 1/10 + j/100`, `N_θ = 256`, `cost := kappaBar u2Sub` and the
late-decision automaton `lateAut5` with `lateAut5_sound`. -/
def u2Problem : SpurProblem where
  G := u2Grid
  w := 5
  w_pos := by norm_num
  A := lateAut5
  P := u2Params
  sound := lateAut5_sound
  cost := kappaBar u2Sub

end

set_option maxRecDepth 100000 in
/-- The instance `TSPCheck2.Upper.instU2` describes `u2Problem`. -/
theorem represents_U2 : Represents instU2 u2Problem :=
  represents_equal instU2 hU2_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    lateAut5 u2Params lateAut5_sound
    (by unfold hU2; norm_num [instU2]) rfl rfl rfl rfl rfl
    (lateAut5_tables_of_eq _ rfl) rfl rfl rfl rfl
    (fun j _ => by simp only [u2Params, instU2, θFinal]; push_cast; ring)

/-- The U2 bound in eventual form for a passed check: for every layout `lay`, if
`certifyU2 instU2 lay sweeps tasks gNum = true`, then `E L_n / √n ≤ gNum / 10^8 + ε` for all
large `n`. -/
theorem expectedTourLength_le_U2_of_certifyU2 (lay : Layout) (sweeps tasks gNum : ℕ)
    (h : certifyU2 instU2 lay sweeps tasks gNum = true) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ (gNum : ℝ) / 10 ^ 8 + ε :=
  expectedTourLength_le_of_certifyU2 u2Problem instU2 represents_U2 lay sweeps tasks gNum h

/-- The U2 bound for every BHH constant: a passed `certifyU2 instU2 lay sweeps tasks gNum` gives
`β ≤ gNum / 10^8`. -/
theorem upper_U2_of_certifyU2 (lay : Layout) (sweeps tasks gNum : ℕ)
    (h : certifyU2 instU2 lay sweeps tasks gNum = true) (β : ℝ)
    (hβ : BHHBounds.IsBHHConstant β) : β ≤ (gNum : ℝ) / 10 ^ 8 :=
  upper_of_certifyU2 u2Problem instU2 represents_U2 lay sweeps tasks gNum h β hβ

/-- The U2 bound for the limit: a passed `certifyU2 instU2 lay sweeps tasks gNum` gives
`L ≤ gNum / 10^8` for every limit `L` of `E L_n / √n`. -/
theorem limit_le_U2_of_certifyU2 (lay : Layout) (sweeps tasks gNum : ℕ)
    (h : certifyU2 instU2 lay sweeps tasks gNum = true) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ)) atTop
      (nhds L)) : L ≤ (gNum : ℝ) / 10 ^ 8 :=
  limit_le_of_certifyU2 u2Problem instU2 represents_U2 lay sweeps tasks gNum h hL

end TSPConstant2
