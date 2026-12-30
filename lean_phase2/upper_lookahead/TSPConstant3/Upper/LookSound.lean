/-
Lookahead package (task B1, 16 December 2026): **soundness of the check** `checkParY` for a problem of
the S1 family. A passed check of any stored table `Vst` gives a table `V` with the inequality (Y1)
`certOpY V s ≤ V s + G / 10^E` at every decision state of `D.toRev`; the table is the full table that
`Vst` stands for, `V (f, c) = rd32 Vst (lposY ly (digits of the classes of c) (e f) l(c)) / 10^E`
(`tableY`).

Proof. `certOpY` sums `π(κ | c) termY` over all decision configurations; `π` is `1 / K` on the
configurations compatible with `c` and `0` elsewhere (`revW_compat`, `revW_not`). For a compatible `κ`
with outcome `(lam, a, b, l2)` (`outOf`) the bracket `termY` is at most the integer term `termL2` of
that outcome divided by `10^E` (`termY_le_termL2`): the minimum over the choices of a frontier state is
bounded by the minimum `minL2` of the check (`bestY_le`, through `minPair_spec`, `choiceCostY_le` and
the gathered block `gatherNextY_spec`), the spur part through phase-1 `spurTerm_le` with the phase-1
row (`rowY_eq_none`, `RJY_eq`, `ThetaJY_eq`, `setupY_flat`). The outcome map is injective on the
compatible configurations (`outcome_inj`) with values in the outcome set `outSet` of the state
(`outOf_mem`), so the sum over `κ` is at most the sum of the terms over all outcomes
(`certOp_sum_le`), which is `stateSumY` (`sum_outTerm`, `termPair_eq`); the check gives
`stateSumY ≤ K (V + G)` (`checkParY_spec`).
-/
import TSPConstant3.Upper.LookCost
import TSPConstant3.Upper.LookRow
import TSPConstant3.Upper.CheckSpecY
import TSPConstant.Upper.Spur.TablesSound

open MeasureTheory Set Real

namespace TSPConstant3

open TSPConstant TSPCheck TSPCheck.Upper TSPCheck2.Upper TSPCheck3.Upper TSPConstant.WP_U5
  TSPConstant.WP_U6b

/-! ## The integer terms of the check -/

/-- The term of the next lookahead cell `l2` of the class pair `ab`: one summand of `termPair`. -/
def termL2 (D : YData) (cw rows rc Vn : Array ℕ) (f ab l2 : ℕ) : ℕ :=
  if D.S.spur.getD f D.S.I.F < D.S.I.F ∧ 0 < rc.getD (ab / D.S.I.Ny) 0 then
    spurTerm D.S.thS D.S.Nth D.S.rtR D.S.rtC ((rc.getD (ab / D.S.I.Ny) 0 - 1) * (D.S.Nth + 1))
      (if l2 = 0 then (minPair D.S.I cw rows Vn f ab).1 else (minPair D.S.I cw rows Vn f ab).2)
      (if l2 = 0 then (minPair D.S.I cw rows Vn (D.S.spur.getD f D.S.I.F) ab).1
        else (minPair D.S.I cw rows Vn (D.S.spur.getD f D.S.I.F) ab).2)
  else if l2 = 0 then (minPair D.S.I cw rows Vn f ab).1 else (minPair D.S.I cw rows Vn f ab).2

/-- The minimum of `minPair` for the next lookahead cell `l2`. -/
def minL2 (I : Inst) (cw rows Vn : Array ℕ) (f ab l2 : ℕ) : ℕ :=
  if l2 = 0 then (minPair I cw rows Vn f ab).1 else (minPair I cw rows Vn f ab).2

/-- `termL2` with the two minima named `minL2`. -/
theorem termL2_eq (D : YData) (cw rows rc Vn : Array ℕ) (f ab l2 : ℕ) :
    termL2 D cw rows rc Vn f ab l2 =
      if D.S.spur.getD f D.S.I.F < D.S.I.F ∧ 0 < rc.getD (ab / D.S.I.Ny) 0 then
        spurTerm D.S.thS D.S.Nth D.S.rtR D.S.rtC ((rc.getD (ab / D.S.I.Ny) 0 - 1) * (D.S.Nth + 1))
          (minL2 D.S.I cw rows Vn f ab l2) (minL2 D.S.I cw rows Vn (D.S.spur.getD f D.S.I.F) ab l2)
      else minL2 D.S.I cw rows Vn f ab l2 := rfl

theorem termPair_eq (D : YData) (cw rows rc Vn : Array ℕ) (f ab : ℕ) (h : D.nLY = 1 ∨ D.nLY = 2) :
    termPair D cw rows rc Vn f ab = ∑ l2 ∈ Finset.range D.nLY, termL2 D cw rows rc Vn f ab l2 := by
  unfold termPair termL2
  rcases h with h | h
  · simp only [h, Finset.sum_range_one, show (1 : ℕ) ≠ 2 by omega, ite_false, Nat.add_zero, ite_true]
  · simp only [h, Finset.sum_range_succ, Finset.sum_range_zero, ite_true, zero_add,
      show (1 : ℕ) ≠ 0 by omega, ite_false]
    split_ifs <;> rfl

/-- The integer term of the outcome `o = (lam, a, b, l2)` at the frontier state `f`. -/
def outTerm (DY : YData) (cf : CfgY) (rc Vn : Array ℕ) (f : ℕ) (o : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  termL2 DY (cf.cw.getD o.1 #[]) (cf.rows.getD o.1 #[]) rc Vn f (o.2.1 * DY.S.I.Ny + o.2.2.1) o.2.2.2

/-- The outcomes `(lam, a, b, l2)` of a state with the lookahead cell `l`. -/
def outSet (DY : YData) (l : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range DY.r ×ˢ (Finset.range DY.S.I.Ng ×ˢ
    (Finset.Ico (l * DY.Nh) (l * DY.Nh + DY.Nh) ×ˢ Finset.range DY.nLY))

/-- The state sum is the sum of the terms of the outcomes. -/
theorem sum_outTerm (DY : YData) (cf : CfgY) (rc Vn : Array ℕ) (f l : ℕ)
    (h : DY.nLY = 1 ∨ DY.nLY = 2) :
    ∑ o ∈ outSet DY l, outTerm DY cf rc Vn f o = stateSumY DY cf rc Vn f l := by
  rw [stateSumY_eq]
  unfold outSet
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_product, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [termPair_eq DY _ _ _ _ _ _ h]
  rfl

/-! ## Arithmetic -/

/-- A sum with weights that vanish off `p` and equal `k` on `p`. -/
theorem ls_sum_le_of_weight {ι : Type*} [Fintype ι] (wt t : ι → ℝ) (p : ι → Prop)
    [DecidablePred p] (k : ℝ) (hk : 0 ≤ k) (B : ι → ℝ) (h0 : ∀ i, ¬ p i → wt i = 0)
    (h1 : ∀ i, p i → wt i = k) (ht : ∀ i, p i → t i ≤ B i) :
    ∑ i, wt i * t i ≤ k * ∑ i ∈ Finset.univ.filter p, B i := by
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases hp : p i
  · rw [ite_eq_left hp, h1 i hp]
    exact mul_le_mul_of_nonneg_left (ht i hp) hk
  · rw [ite_eq_right hp, h0 i hp, zero_mul]

theorem ls_mul_div_le {a b k s : ℝ} (hk : 0 ≤ k) (hs : 0 < s) (h : a ≤ b) :
    k * (a / s) ≤ k / s * b := by
  have e : k * (a / s) = k / s * a := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left h (div_nonneg hk hs.le)

theorem ls_final {K s v G E : ℕ} (hK : 0 < K) (h : s ≤ K * (v + G)) :
    1 / (K : ℝ) / 10 ^ E * (s : ℝ) ≤ (v : ℝ) / 10 ^ E + (G : ℝ) / 10 ^ E := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have h10 : (0 : ℝ) < 10 ^ E := by positivity
  have h' : (s : ℝ) ≤ K * ((v : ℝ) + G) := by exact_mod_cast h
  rw [← add_div, show 1 / (K : ℝ) / 10 ^ E * (s : ℝ) = (s / K) / 10 ^ E by ring]
  refine div_le_div_of_nonneg_right ?_ h10.le
  rw [div_le_iff₀ hK', mul_comm]
  exact h'

theorem ls_mem_Ico {b N l : ℕ} (hN : 0 < N) (h : b / N = l) :
    b ∈ Finset.Ico (l * N) (l * N + N) := by
  rw [Finset.mem_Ico, ← h]
  have h1 := Nat.div_add_mod' b N
  have h2 := Nat.mod_lt b hN
  constructor <;> omega

/-! ## The bracket of (Y1) -/

theorem RJY_zero {R : RevGrids} (P : RevSpurParams R) (κ : R.DConf) : P.RJY κ 0 = 0 := by
  rcases h : P.rowY κ with _ | ⟨δ, e⟩
  · simp [RevSpurParams.RJY, h]
  · simp [RevSpurParams.RJY, h]

theorem ThetaJY_zero {R : RevGrids} (P : RevSpurParams R) (κ : R.DConf) : P.ThetaJY κ 0 = 0 := by
  simp [RevSpurParams.ThetaJY]

/-- The bracket of (Y1) is at most the minimum for the choices of `f` (threshold index `0`). -/
theorem termY_le_best (Q : RevProblem) (V : Q.State → ℝ) (s : Q.State) (κ : Q.R.DConf) :
    Q.termY V s κ ≤ Q.bestValueY V s.1 κ := by
  rcases hs : Q.A.spurTo s.1 with _ | f'
  · simp only [RevProblem.termY, hs]; exact le_rfl
  rcases hr : Q.P.rowY κ with _ | x
  · simp only [RevProblem.termY, hs, hr]; exact le_rfl
  simp only [RevProblem.termY, hs, hr]
  refine (Finset.inf'_le_iff _).mpr ⟨0, by simp, le_of_eq ?_⟩
  rw [RJY_zero, ThetaJY_zero]
  ring

/-- In the spur case the bracket is at most its value at every threshold index. -/
theorem termY_le_J (Q : RevProblem) (V : Q.State → ℝ) (s : Q.State) (κ : Q.R.DConf) {f' : Q.A.F}
    {x : ℤ × ℕ} (hs : Q.A.spurTo s.1 = some f') (hr : Q.P.rowY κ = some x) {J : ℕ}
    (hJ : J ≤ Q.P.Nθ) :
    Q.termY V s κ ≤ (1 - Q.P.RJY κ J) * Q.bestValueY V s.1 κ +
      Q.P.RJY κ J * Q.bestValueY V f' κ + Q.P.ThetaJY κ J := by
  simp only [RevProblem.termY, hs, hr]
  exact (Finset.inf'_le_iff _).mpr ⟨J, Finset.mem_range.mpr (by omega), le_rfl⟩

/-! ## The loop data of an instance -/

/-- The tests of `setupYOk` that the proof reads. -/
theorem setupYOk_parts {Y : YInst} (hok : setupYOk Y = true) :
    Y.base.d = 2 ∧ Y.base.E = 1 ∧ 0 < Y.base.theta0 ∧ 0 < Y.base.thetaStep ∧
      (spurData Y.base).ok = true ∧ (Y.nLY = 1 ∨ Y.nLY = 2) ∧ Y.base.Ny % Y.nLY = 0 := by
  have hok1 := hok
  simp only [setupYOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at hok1
  obtain ⟨⟨⟨⟨⟨hS0, -⟩, hnLY⟩, hdvdNy⟩, -⟩, -⟩ := hok1
  simp only [setupSOk, Bool.and_eq_true, decide_eq_true_eq] at hS0
  obtain ⟨⟨⟨⟨⟨⟨-, hd⟩, hE⟩, -⟩, hθ0⟩, hθs⟩, hsd⟩ := hS0
  exact ⟨hd, hE, hθ0, hθs, hsd, hnLY, hdvdNy⟩

/-- The flat row arrays of `setupY` at a row of the row table. -/
theorem setupY_flat (Y : YInst) {e1 g1 g2 b J : ℕ} (he : e1 ≤ 1) (hg1 : g1 < Y.base.Ng)
    (hg2 : g2 < Y.base.Ng) (hb : b < Y.base.Ny) (hdir : dirN Y.base.Ny Y.base.ke b ≠ 0)
    (he0 : e1 = 0 → g2 = 0) (hJ : J ≤ Y.base.Ntheta) :
    (setupY Y).S.rtR.getD (rowCode Y.base.Ng Y.base.Ny e1 g1 g2 b * ((setupY Y).S.Nth + 1) + J) 0 =
        ((rowEntries (spurData Y.base) Y.base e1 g1 g2 b).getD J (0, 0)).1 ∧
      (setupY Y).S.rtC.getD (rowCode Y.base.Ng Y.base.Ny e1 g1 g2 b * ((setupY Y).S.Nth + 1) + J)
          0 = ((rowEntries (spurData Y.base) Y.base e1 g1 g2 b).getD J (0, 0)).2 := by
  have hrt := rowTable_getD (P := Y.base) (spurData Y.base) he hg1 hg2 hb hdir he0
  have hlt := rowCode_lt (P := Y.base) he hg1 hg2 hb
  have hsz : rowCode Y.base.Ng Y.base.Ny e1 g1 g2 b < (rowTable (spurData Y.base) Y.base).size := by
    simpa [rowTable] using hlt
  have h1 := flat_getD_fst (rowTable (spurData Y.base) Y.base) (Y.base.Ntheta + 1) _ J
    (by omega) hsz
  have h2 := flat_getD_snd (rowTable (spurData Y.base) Y.base) (Y.base.Ntheta + 1) _ J
    (by omega) hsz
  rw [hrt] at h1 h2
  exact ⟨h1, h2⟩

namespace LookData

variable {D : LookData}

/-! ## The table and the outcomes -/

/-- The full table of the stored table `Vst`: `V (f, c) = rd32 Vst (lposY …) / 10^E`. -/
noncomputable def tableY (D : LookData) (Y : YInst) (e : D.Q0.A.F ≃ Fin Y.base.aut.nF)
    (ly : LayoutY) (Vst : ByteArray) : D.toRev.State → ℝ := fun s =>
  (rd32 Vst (lposY ly (cfgDigits D.Q0 (D.toP1 s.2)).toArray (e s.1) (D.lOf s.2)) : ℝ) /
    10 ^ Y.base.scaleExp

/-- The outcome `(lam, a, b, l2)` of a decision configuration. -/
noncomputable def outOf (D : LookData) (κ : D.grids.DConf) : ℕ × ℕ × ℕ × ℕ :=
  (D.lamOf κ, (D.aOf κ : ℕ), (D.bOf κ : ℕ), D.l2Of κ)

/-! ## Configuration indices -/

theorem decode_setupY {Y : YInst} (hY : RepresentsY Y D) (c : D.grids.Config) :
    decodeList (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c)) (setupY Y).S.I.rad =
      cfgDigits D.Q0 (D.toP1 c) := by
  have hrad : (setupY Y).S.I.rad = radList Y.base.Ng Y.base.Ny D.Q0.w := by
    rw [hY.base.w_eq]; rfl
  rw [hrad]
  exact decode_cIdx hY.base.Ng_eq hY.base.Ny_eq _

theorem cIdx_lt_setupY {Y : YInst} (hY : RepresentsY Y D) (c : D.grids.Config) :
    cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) < (setupY Y).S.I.NL * (setupY Y).S.I.P := by
  have h := cIdx_lt hY.base.Ng_eq hY.base.Ny_eq (D.toP1 c)
  have hw := hY.base.w_eq
  have hw3 := D.w3
  show _ < Y.base.Ny * (Y.base.Ng * Y.base.Ny) ^ (Y.base.aut.w - 2) * (Y.base.Ng * Y.base.Ny)
  rw [← hw]
  calc _ < Y.base.Ny * (Y.base.Ng * Y.base.Ny) ^ (D.Q0.w - 1) := h
    _ = Y.base.Ny * (Y.base.Ng * Y.base.Ny) ^ (D.Q0.w - 2) * (Y.base.Ng * Y.base.Ny) := by
      rw [show D.Q0.w - 1 = D.Q0.w - 2 + 1 by omega, pow_succ]; ring

/-- The rows of the configuration of `c` are the phase-1 rows of its digits. -/
theorem rowsOfCfg_getD {Y : YInst} (hY : RepresentsY Y D) (c : D.grids.Config)
    (a : Fin D.Q0.G.Ng) :
    (rowsOfCfg (setupY Y).S (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c))).getD a 0 =
      rowOfDigits Y.base.Ng Y.base.Ny Y.base.ke (cfgDigits D.Q0 (D.toP1 c)).toArray a := by
  have ha : (a : ℕ) < Y.base.Ng := by rw [← hY.base.Ng_eq]; exact a.isLt
  have e1 : rowsOfCfg (setupY Y).S (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c)) =
      (Array.range Y.base.Ng).map fun a => rowOfDigits Y.base.Ng Y.base.Ny Y.base.ke
        (decodeList (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c)) (setupY Y).S.I.rad).toArray a :=
    rfl
  rw [e1, decode_setupY hY c]
  exact getD_map_range _ ha _

/-- The digits of the configuration after the decision are those of the next configuration of the
check: low group `c mod NL`, class pair `a Ny + b`. -/
theorem next_digits {Y : YInst} (hY : RepresentsY Y D) {c : D.grids.Config} {κ : D.grids.DConf}
    (hc : D.grids.compat c κ) :
    cfgDigits D.Q0 (D.toP1 (D.grids.shift κ)) =
      decodeList (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) % (setupY Y).S.I.NL * (setupY Y).S.I.P +
        ((D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ)) (setupY Y).S.I.rad := by
  have hP := hY.base
  have hw := hP.w_eq
  have hw2' : 2 ≤ D.Q0.w := by have := D.w3; omega
  have hNL : (setupY Y).S.I.NL = Y.base.Ny * (Y.base.Ng * Y.base.Ny) ^ (D.Q0.w - 2) := by
    rw [hw]; rfl
  have hPP : (setupY Y).S.I.P = Y.base.Ng * Y.base.Ny := rfl
  have hrad : (setupY Y).S.I.rad = radList Y.base.Ng Y.base.Ny D.Q0.w := by
    rw [hw]; rfl
  rw [toP1_shift hc, ← decode_cIdx hP.Ng_eq hP.Ny_eq, cIdx_next hP.Ng_eq hP.Ny_eq hw2', hNL, hPP,
    hrad]
  congr 1
  ring

/-! ## The bound of one decision configuration -/

/-- The minimum over the choices of a frontier state `g` is at most the minimum `minL2` of the
check for the outcome of `κ`. -/
theorem bestY_le {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true)
    (e : D.Q0.A.F ≃ Fin Y.base.aut.nF)
    (he : ∀ f, (D.Q0.A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val),
      (e p.2).val)) = Y.base.aut.choices (e f).val)
    (ly : LayoutY) (Vst : ByteArray) {c : D.grids.Config} {κ : D.grids.DConf}
    (hc : D.grids.compat c κ) {cw rows Vn : Array ℕ} {ab : ℕ}
    (hcw : cw = (prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray).cw.getD (D.lamOf κ) #[])
    (hrows : rows =
      (prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray).rows.getD (D.lamOf κ) #[])
    (hVn : Vn = gatherNextY (setupY Y).S.I ly Vst
      (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) % (setupY Y).S.I.NL))
    (hab : ab = (D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ) (g : D.Q0.A.F) :
    D.toRev.bestValueY (tableY D Y e ly Vst) g κ ≤
      (minL2 (setupY Y).S.I cw rows Vn (e g) ab (D.l2Of κ) : ℝ) / 10 ^ Y.base.scaleExp := by
  have hP := hY.base
  have hl2 : D.l2Of κ < 2 := by
    have h1 := l2_lt κ
    rw [hY.nLY_eq] at h1
    rcases (setupYOk_parts hok).2.2.2.2.2.1 with h | h <;> omega
  have habP : ab < (setupY Y).S.I.P := by
    have h1 : (D.aOf κ : ℕ) < Y.base.Ng := by rw [← hP.Ng_eq]; exact (D.aOf κ).isLt
    have h2 : (D.bOf κ : ℕ) < Y.base.Ny := by rw [← hP.Ny_eq]; exact (D.bOf κ).isLt
    rw [hab]
    show _ < Y.base.Ng * Y.base.Ny
    nlinarith
  have hlt := chPtr_lt e he g
  obtain ⟨q, hq1, hq2, hq3⟩ := minPair_spec (setupY Y).S.I cw rows Vn (e g) ab hlt (D.l2Of κ) hl2
  obtain ⟨p, hp, hp1, hp2⟩ := exists_choice e he g hq1 hq2
  have hqn : q < (setupY Y).S.I.nch :=
    lt_of_lt_of_le hq2 (getD_le_foldl_max Y.base.aut.chPtr ((e g : ℕ) + 1))
  have hcost := choiceCostY_le hY hok hc hqn p.1 hp1
  rw [← hcw, ← hrows, ← hab] at hcost
  have hF : (setupY Y).S.I.chNext.getD q 0 < (setupY Y).S.I.F := by
    have h := (e p.2).isLt
    rw [hp2] at h
    exact h
  have hgat := gatherNextY_spec (setupY Y).S.I ly Vst
    (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) % (setupY Y).S.I.NL) habP hF hl2
  rw [← hVn] at hgat
  have hread : tableY D Y e ly Vst (p.2, D.grids.shift κ) =
      ((Vn.getD (2 * (ab * (setupY Y).S.I.F + (setupY Y).S.I.chNext.getD q 0) + D.l2Of κ) 0 : ℕ) :
        ℝ) / 10 ^ Y.base.scaleExp := by
    rw [hgat, hab]
    have hp2' : ((e p.2 : Fin Y.base.aut.nF) : ℕ) = (setupY Y).S.I.chNext.getD q 0 := hp2
    show (rd32 Vst (lposY ly (cfgDigits D.Q0 (D.toP1 (D.grids.shift κ))).toArray (e p.2)
      (D.lOf (D.grids.shift κ))) : ℝ) / 10 ^ Y.base.scaleExp = _
    rw [next_digits hY hc, hp2']
    rfl
  have hq3' : minL2 (setupY Y).S.I cw rows Vn (e g) ab (D.l2Of κ) =
      cw.getD q 0 + rows.getD ((setupY Y).S.I.rowB.getD q 0 + ab) 0 +
        Vn.getD (2 * (ab * (setupY Y).S.I.F + (setupY Y).S.I.chNext.getD q 0) + D.l2Of κ) 0 := hq3
  unfold RevProblem.bestValueY
  refine (listMin_le' _ _ _ p hp).trans ?_
  refine le_of_le_of_eq (add_le_add hcost (le_of_eq hread)) ?_
  rw [hq3']
  push_cast
  ring

/-- **The bound of one decision configuration**: for a compatible `κ` the bracket of (Y1) is at
most the integer term `termL2` of its outcome divided by `10^E`. -/
theorem termY_le_termL2 {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true)
    (e : D.Q0.A.F ≃ Fin Y.base.aut.nF)
    (he : ∀ f, (D.Q0.A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val),
      (e p.2).val)) = Y.base.aut.choices (e f).val)
    (hsp : ∀ f, (D.Q0.A.spurTo f).map (fun f' => (e f').val) = Y.base.aut.spur (e f).val)
    (ly : LayoutY) (Vst : ByteArray) (f : D.Q0.A.F) {c : D.grids.Config} {κ : D.grids.DConf}
    (hc : D.grids.compat c κ) {cw rows rc Vn : Array ℕ} {ab : ℕ}
    (hcw : cw = (prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray).cw.getD (D.lamOf κ) #[])
    (hrows : rows =
      (prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray).rows.getD (D.lamOf κ) #[])
    (hrc : rc = rowsOfCfg (setupY Y).S (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c)))
    (hVn : Vn = gatherNextY (setupY Y).S.I ly Vst
      (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) % (setupY Y).S.I.NL))
    (hab : ab = (D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ) :
    D.toRev.termY (tableY D Y e ly Vst) (f, c) κ ≤
      (termL2 (setupY Y) cw rows rc Vn (e f) ab (D.l2Of κ) : ℝ) / 10 ^ Y.base.scaleExp := by
  have hP := hY.base
  obtain ⟨hd, hE, hθ0, hθs, hsd, -, -⟩ := setupYOk_parts hok
  have hw2' : 2 ≤ D.Q0.w := by have := D.w3; omega
  have hS10 : (0 : ℝ) < 10 ^ Y.base.scaleExp := by positivity
  have hbest := fun g => bestY_le hY hok e he ly Vst hc hcw hrows hVn hab g
  have hT0 := (termY_le_best D.toRev (tableY D Y e ly Vst) (f, c) κ).trans (hbest f)
  rw [termL2_eq]
  by_cases hcond : (setupY Y).S.spur.getD (e f) (setupY Y).S.I.F < (setupY Y).S.I.F ∧
    0 < rc.getD (ab / (setupY Y).S.I.Ny) 0
  swap
  · rw [ite_eq_right hcond]
    exact hT0
  rw [ite_eq_left hcond]
  obtain ⟨ht, hr⟩ := hcond
  -- the spur target
  have ht' : Y.base.aut.spurTo.getD (e f) Y.base.aut.nF < Y.base.aut.nF := ht
  have hspur : Y.base.aut.spur (e f) = some (Y.base.aut.spurTo.getD (e f) Y.base.aut.nF) := by
    unfold AutTables.spur
    simp only [ht', ↓reduceIte]
  rw [← hsp f] at hspur
  obtain ⟨f', hf', hef'⟩ := Option.map_eq_some_iff.mp hspur
  have hef'' : (setupY Y).S.spur.getD (e f) (setupY Y).S.I.F = ((e f' : Fin _) : ℕ) := hef'.symm
  -- the row
  have hdiv : ab / (setupY Y).S.I.Ny = (D.aOf κ : ℕ) := by
    have hb' : (D.bOf κ : ℕ) < Y.base.Ny := by rw [← hP.Ny_eq]; exact (D.bOf κ).isLt
    rw [hab]
    show ((D.aOf κ : ℕ) * Y.base.Ny + D.bOf κ) / Y.base.Ny = D.aOf κ
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hb', zero_add]
  have hrcA : rc.getD (D.aOf κ) 0 =
      rowOfDigits Y.base.Ng Y.base.Ny Y.base.ke (cfgDigits D.Q0 (D.toP1 c)).toArray (D.aOf κ) := by
    rw [hrc]
    exact rowsOfCfg_getD hY c (D.aOf κ)
  rw [hdiv, hrcA] at hr
  rw [hef'', hdiv, hrcA]
  obtain ⟨ρ, hρ, e1, g1, g2, hρe, he1, hdir, hg1, hg2, hg1l, hg2l, he0, hbl, hcode⟩ :=
    rowOf_spec hP hd hE hw2' (D.toP1 c) (D.aOf κ) hr
  rw [hcode]
  have hrowY : D.toRev.P.rowY κ ≠ none := by
    intro h0
    have h1 : D.Q0.rowOf (D.toP1 c) (D.aOf κ) = none := (rowY_eq_none hc).mp h0
    rw [hρ] at h1
    simp at h1
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp hrowY
  have hNθ : D.Q0.P.Nθ = Y.base.Ntheta := hP.Ntheta_eq
  refine spurTerm_le _ _ _ _ _ _ _ hS10 (hbest f) (hbest f')
    (R := D.Q0.P.RJ ρ) (θ := D.Q0.P.θ) (Θ := D.Q0.P.ThetaJ ρ) (st := (Y.base.thetaStep : ℝ))
    ?_ (fun J => RJ_mem D.Q0.P ρ J) ?_ ?_ (termY_le_best D.toRev (tableY D Y e ly Vst) (f, c) κ) ?_
  · -- the entries of the row
    intro J hJ1 hJ
    have hJ' : J ≤ Y.base.Ntheta := hJ
    obtain ⟨h1, h2⟩ := setupY_flat Y he1 hg1l hg2l hbl
      (fun h0 => hdir ((dirN_spec hP ρ.b ρ.b).1.mp h0)) he0 hJ'
    have hs := rowEntries_sound hP hsd hθ0 hθs ρ hρe he1 hdir hg1 hg2 J hJ1 hJ'
    rw [← h1, ← h2] at hs
    exact hs
  · -- the thresholds
    intro J hJ1 hJ
    have hJ' : J ≤ Y.base.Ntheta := hJ
    rw [theta_eq_of hP (Finset.mem_Icc.mpr ⟨hJ1, hJ'⟩)]
    exact thetaScaled_ge hJ'
  · -- `Θ_J`
    intro J hJ1 hJ
    have hJ' : J ≤ D.Q0.P.Nθ := by rw [hNθ]; exact hJ
    exact thetaJ_eq D.Q0.P ρ (θ0 := (Y.base.theta0 : ℝ)) (fun j hj => by
      rw [hNθ] at hj; exact hP.theta_eq j hj) hJ1 hJ'
  · -- the bracket at every threshold index
    intro J _ hJ
    have hJ' : J ≤ D.toRev.P.Nθ := by
      show J ≤ D.Q0.P.Nθ
      rw [hNθ]; exact hJ
    have h := termY_le_J D.toRev (tableY D Y e ly Vst) (f, c) κ hf' hx hJ'
    have hRJ : D.toRev.P.RJY κ J = D.Q0.P.RJ ρ J := RJY_eq hc hρ J
    have hTh : D.toRev.P.ThetaJY κ J = D.Q0.P.ThetaJ ρ J := ThetaJY_eq hc hρ J
    rw [hRJ, hTh] at h
    exact h

/-! ## The sum over the decision configurations -/

/-- The outcome of a compatible decision configuration is an outcome of the state. -/
theorem outOf_mem {Y : YInst} (hY : RepresentsY Y D) (hdvd : D.nLY ∣ D.Q0.G.Ny)
    {c : D.grids.Config} {κ : D.grids.DConf} (hc : D.grids.compat c κ) :
    D.outOf κ ∈ outSet (setupY Y) (D.lOf c) := by
  have hNh0 : 0 < D.Q0.G.Ny / D.nLY := Nat.div_pos (Nat.le_of_dvd D.Q0.G.Ny_pos hdvd) D.nLY_pos
  have hNh : (setupY Y).Nh = D.Q0.G.Ny / D.nLY := by
    show Y.base.Ny / Y.nLY = _
    rw [hY.nLY_eq, hY.base.Ny_eq]
  have hbd := b_div hY hdvd hc
  unfold outSet
  refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩⟩
  · exact Finset.mem_range.mpr (show D.lamOf κ < Y.r by rw [← hY.r_eq]; exact lam_lt κ)
  · exact Finset.mem_range.mpr
      (show (D.aOf κ : ℕ) < Y.base.Ng by rw [← hY.base.Ng_eq]; exact (D.aOf κ).isLt)
  · rw [hNh]
    exact ls_mem_Ico hNh0 hbd
  · exact Finset.mem_range.mpr (show D.l2Of κ < Y.nLY by rw [← hY.nLY_eq]; exact l2_lt κ)

/-- The sum over the decision configurations is at most `1 / (K 10^E)` times the sum of the terms
over the outcomes of the state. -/
theorem certOp_sum_le {Y : YInst} (hY : RepresentsY Y D) (hdvd : D.nLY ∣ D.Q0.G.Ny)
    (c : D.grids.Config) (t : D.grids.DConf → ℝ) (Tn : ℕ × ℕ × ℕ × ℕ → ℕ) (E : ℕ)
    (ht : ∀ κ, D.grids.compat c κ → t κ ≤ (Tn (D.outOf κ) : ℝ) / 10 ^ E) :
    ∑ κ : D.grids.DConf, D.grids.revW c κ * t κ ≤
      1 / ((D.r * D.Q0.G.Ng * D.Q0.G.Ny : ℕ) : ℝ) / 10 ^ E *
        ((∑ x ∈ outSet (setupY Y) (D.lOf c), Tn x : ℕ) : ℝ) := by
  classical
  have hk : (0 : ℝ) ≤ 1 / ((D.r * D.Q0.G.Ng * D.Q0.G.Ny : ℕ) : ℝ) := by positivity
  have h10 : (0 : ℝ) < 10 ^ E := by positivity
  have h1 := ls_sum_le_of_weight (fun κ => D.grids.revW c κ) t (D.grids.compat c) _ hk
    (fun κ => (Tn (D.outOf κ) : ℝ) / 10 ^ E) (fun κ hc => revW_not hc)
    (fun κ hc => revW_compat hY hdvd hc) ht
  have hinj : Set.InjOn D.outOf
      ((Finset.univ.filter (D.grids.compat c) : Finset D.grids.DConf) : Set D.grids.DConf) := by
    intro κ hκ κ' hκ' heq
    have hc1 : D.grids.compat c κ := (Finset.mem_filter.mp (Finset.mem_coe.mp hκ)).2
    have hc2 : D.grids.compat c κ' := (Finset.mem_filter.mp (Finset.mem_coe.mp hκ')).2
    have h1 : D.lamOf κ = D.lamOf κ' := congrArg Prod.fst heq
    have h2 : (D.aOf κ : ℕ) = D.aOf κ' := congrArg (fun x => x.2.1) heq
    have h3 : (D.bOf κ : ℕ) = D.bOf κ' := congrArg (fun x => x.2.2.1) heq
    have h4 : D.l2Of κ = D.l2Of κ' := congrArg (fun x => x.2.2.2) heq
    exact outcome_inj hY hdvd hc1 hc2 (Fin.ext h2) (Fin.ext h3) h4 h1
  have hsub : (Finset.univ.filter (D.grids.compat c)).image D.outOf ⊆
      outSet (setupY Y) (D.lOf c) := by
    intro x hx
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.mp hx
    exact outOf_mem hY hdvd (Finset.mem_filter.mp hκ).2
  have h2 : ∑ κ ∈ Finset.univ.filter (D.grids.compat c), (Tn (D.outOf κ) : ℝ) / 10 ^ E =
      (∑ x ∈ (Finset.univ.filter (D.grids.compat c)).image D.outOf, (Tn x : ℝ)) / 10 ^ E := by
    rw [Finset.sum_image hinj, Finset.sum_div]
  have h3 : ∑ x ∈ (Finset.univ.filter (D.grids.compat c)).image D.outOf, (Tn x : ℝ) ≤
      ∑ x ∈ outSet (setupY Y) (D.lOf c), (Tn x : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.cast_nonneg _
  refine h1.trans ?_
  rw [h2, Nat.cast_sum]
  exact ls_mul_div_le hk h10 h3

/-! ## Soundness of the check -/

/-- **Soundness of the check of a stored table**: for every layout `ly` and stored table `Vst`, a
passed `checkParY` gives a table with the inequality (Y1) at every decision state. -/
theorem certOpY_le_of_checkParY {Y : YInst} (hY : RepresentsY Y D) (hok : setupYOk Y = true)
    (ly : LayoutY) (Vst : ByteArray) (G tasks : ℕ)
    (h : checkParY (setupY Y) ly Vst G tasks = true) :
    ∃ V : D.toRev.State → ℝ, ∀ s, D.toRev.certOpY V s ≤ V s + (G : ℝ) / 10 ^ Y.base.scaleExp := by
  obtain ⟨-, -, -, -, -, hnLY, hdvdNy⟩ := setupYOk_parts hok
  have hP := hY.base
  obtain ⟨e, he, hsp⟩ := hP.aut_eq
  have hNg := hP.Ng_eq
  have hNy := hP.Ny_eq
  have hchk := checkParY_spec (setupY Y) ly Vst G tasks h
  have hnLYY : (setupY Y).nLY = 1 ∨ (setupY Y).nLY = 2 := hnLY
  have hdvd : D.nLY ∣ D.Q0.G.Ny := by
    rw [hY.nLY_eq, hNy]; exact Nat.dvd_of_mod_eq_zero hdvdNy
  have hKY : (setupY Y).K = D.r * D.Q0.G.Ng * D.Q0.G.Ny := by
    show Y.r * Y.base.Ng * Y.base.Ny = _
    rw [hY.r_eq, hNg, hNy]
  have hK0 : 0 < D.r * D.Q0.G.Ng * D.Q0.G.Ny :=
    Nat.mul_pos (Nat.mul_pos D.r_pos D.Q0.G.Ng_pos) D.Q0.G.Ny_pos
  refine ⟨tableY D Y e ly Vst, fun s => ?_⟩
  obtain ⟨f, c⟩ := s
  -- the check at the state
  have hl : D.lOf c < (setupY Y).nLY := by
    have := (c.1 ⟨0, by have := D.w3; show 0 < D.Q0.w + 1; omega⟩).isLt
    show D.lOf c < Y.nLY
    rw [← hY.nLY_eq]
    exact this
  have hstate := hchk _ (cIdx_lt_setupY hY c) (e f) (e f).isLt (D.lOf c) hl
  rw [decode_setupY hY c, hKY] at hstate
  -- the bound of every compatible decision configuration
  have hterm : ∀ κ : D.grids.DConf, D.grids.compat c κ →
      D.toRev.termY (tableY D Y e ly Vst) (f, c) κ ≤
        (outTerm (setupY Y) (prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray)
          (rowsOfCfg (setupY Y).S (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c)))
          (gatherNextY (setupY Y).S.I ly Vst
            (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) % (setupY Y).S.I.NL))
          (e f) (D.outOf κ) : ℝ) / 10 ^ Y.base.scaleExp :=
    fun κ hc => termY_le_termL2 hY hok e he hsp ly Vst f hc rfl rfl rfl rfl rfl
  have hsum := certOp_sum_le hY hdvd c (fun κ => D.toRev.termY (tableY D Y e ly Vst) (f, c) κ)
    (outTerm (setupY Y) (prepCfgY (setupY Y) (cfgDigits D.Q0 (D.toP1 c)).toArray)
      (rowsOfCfg (setupY Y).S (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c)))
      (gatherNextY (setupY Y).S.I ly Vst
        (cIdx D.Q0 Y.base.Ng Y.base.Ny (D.toP1 c) % (setupY Y).S.I.NL))
      (e f)) Y.base.scaleExp hterm
  rw [sum_outTerm _ _ _ _ _ _ hnLYY] at hsum
  show ∑ κ : D.grids.DConf, D.grids.revW c κ * D.toRev.termY (tableY D Y e ly Vst) (f, c) κ ≤
    (rd32 Vst (lposY ly (cfgDigits D.Q0 (D.toP1 c)).toArray (e f) (D.lOf c)) : ℝ) /
      10 ^ Y.base.scaleExp + (G : ℝ) / 10 ^ Y.base.scaleExp
  exact hsum.trans (ls_final hK0 hstate)

end LookData

end TSPConstant3
