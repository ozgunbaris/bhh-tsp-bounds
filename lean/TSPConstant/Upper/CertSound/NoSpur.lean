/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.CertSound
import TSPConstant.Upper.Coupling
import TSPConstant.Upper.Final

/-!
# Checked instances without spurs

Helper module of WP-U5 (BLUEPRINT.md Sections 5.7 and 7.2; INTERFACE_PROBLEMS.md, WP0 item 7):
milestone M5a without Theorem 9.11.

* `expectedTourLength_le_of_certify_noSpur`, `upper_of_certify_noSpur`: Theorem 9.1(a)
  (`ub:thm:main`) for a passed check, from `expectedTourLength_div_sqrt_le_of_cert_noSpur`
  (`Upper/Coupling`, WP-U4) and `certOp_le_of_certify`; the edge bound comes from
  `Represents.cost_eq` and `kappaBar_isEdgeBound` (Lemma 9.6).
* `represents_equal`: one bridge to `Represents` for every problem whose grid is
  `equalStripGrid`, whose cost is `kappaBar (equalSubGrid …)` (paper:3150-3153) and whose spur
  parameters match the instance (review of WP-U2, finding 2, Option 1).
* `lateAut4_noSpur_tables`, `lateAut5_noSpur_tables`: the field `aut_eq` for the automata without
  spurs from the index tables `TSPCheck.Upper.lateAutTables4NoSpur`, `lateAutTables5NoSpur`
  (equal by `rfl` to `WP_U2.autTablesOf` of the Mathlib-side tables).
* `ciProblem`, `represents_ci`: the CI instance (`w = 4`, `4 × 6` classes, `h = hFinal`, `m = 3`,
  `T = 24`, no spurs) and `p08437Problem`, `represents_08437` (`w = 5`, `5 × 7`, `m = 3`,
  `T = 12`, no spurs).
-/

namespace TSPConstant

open Filter TSPCheck.Upper

/-- A passed check has `ke = 0`. -/
theorem ke_eq_zero_of_certify {P : UInst} {sweeps tasks gNum : ℕ}
    (h : certify P sweeps tasks gNum = true) : P.ke = 0 := by
  unfold certify at h
  split_ifs at h with hke
  exact hke

/-- **Theorem 9.1(a) for a checked instance**, eventual form: a passed check of an instance that
represents `Q` gives `E L_n / √n ≤ gNum / 10^E + ε` for all large `n`. -/
theorem expectedTourLength_le_of_certify_noSpur (Q : SpurProblem) (P : UInst)
    (hP : Represents P Q) (sweeps tasks gNum : ℕ) (h : certify P sweeps tasks gNum = true) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ (gNum : ℝ) / 10 ^ P.scaleExp + ε := by
  obtain ⟨V, hV⟩ := certOp_le_of_certify Q P hP sweeps tasks gNum h
  obtain ⟨S, -, -, -, hc⟩ := hP.cost_eq
  have hcost : IsEdgeBound Q.G Q.cost := hc ▸ kappaBar_isEdgeBound S
  have hke : Q.P.ke = 0 := hP.ke_eq.trans (ke_eq_zero_of_certify h)
  refine expectedTourLength_div_sqrt_le_of_cert_noSpur Q hke hcost V _ fun s => ?_
  have := hV s
  unfold SpurProblem.certOp at this
  simp only [WP_U5.term_eq_bestValue hke] at this
  exact this

/-- Theorem 9.1(a) for a checked instance: `β ≤ gNum / 10^E`. -/
theorem upper_of_certify_noSpur (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (sweeps tasks gNum : ℕ) (h : certify P sweeps tasks gNum = true) (β : ℝ)
    (hβ : BHHBounds.IsBHHConstant β) : β ≤ (gNum : ℝ) / 10 ^ P.scaleExp :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_of_certify_noSpur Q P hP sweeps tasks gNum h ε hε)

/-- **The bridge to `Represents`** for a problem built from `equalStripGrid` and `equalSubGrid`:
the classes, sub-classes and costs follow from the parameters, the automaton from `haut`. -/
theorem represents_equal (P : UInst) {h : ℝ} (hh : 0 < h) {Ng Ny : ℕ} (hNg : 0 < Ng)
    (hNy : 0 < Ny) {m T : ℕ} (hm : 0 < m) {w : ℕ} (hw : 1 ≤ w) (A : FrontierAutomaton w)
    (SP : SpurParams (equalStripGrid h hh Ng Ny hNg hNy) w) (sound : A.Sound SP.d)
    (hh' : h = (P.hNum : ℝ) / 2 ^ P.hExp) (hNg' : Ng = P.Ng) (hNy' : Ny = P.Ny) (hm' : m = P.m)
    (hT' : T = P.T) (hw' : P.aut.w = w)
    (haut : ∃ e : A.F ≃ Fin P.aut.nF,
      (∀ f, (A.trans f).map (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        P.aut.choices (e f).val) ∧
      ∀ f, (A.spurTo f).map (fun f' => (e f').val) = P.aut.spur (e f).val)
    (hd : SP.d = P.d) (hE : SP.E = P.E) (hke : SP.ke = P.ke) (hNθ : SP.Nθ = P.Ntheta)
    (hθ : ∀ j ∈ Finset.Icc 1 P.Ntheta, SP.θ j = (P.theta0 : ℝ) + j * (P.thetaStep : ℝ)) :
    Represents P
      { G := equalStripGrid h hh Ng Ny hNg hNy, w := w, w_pos := hw, A := A, P := SP,
        sound := sound, cost := kappaBar (equalSubGrid h hh Ng Ny hNg hNy m T hm) } := by
  subst hNg' hNy' hm' hT'
  exact
    { w_eq := hw'.symm
      h_eq := hh'
      Ng_eq := rfl
      Ny_eq := rfl
      q_eq := fun _ => rfl
      t_eq := fun _ => rfl
      cost_eq := ⟨equalSubGrid h hh P.Ng P.Ny hNg hNy P.m P.T hm, rfl, fun _ => rfl,
        fun _ _ => rfl, rfl⟩
      aut_eq := haut
      d_eq := hd
      E_eq := hE
      ke_eq := hke
      Ntheta_eq := hNθ
      theta_eq := hθ }

/-! ## The automata without spurs -/

/-- The field `aut_eq` for `lateAut4.noSpur` from the index tables without spur targets. -/
theorem lateAut4_noSpur_tables (T : AutTables)
    (hT : T = WP_U2.autTablesOf 4 41 lateTable4 (List.replicate 41 41)) :
    ∃ e : lateAut4.noSpur.F ≃ Fin T.nF,
      (∀ f, (lateAut4.noSpur.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, (lateAut4.noSpur.spurTo f).map (fun f' => (e f').val) = T.spur (e f).val := by
  subst hT
  have hlen : lateTable4.length = 41 := by decide
  refine ⟨Equiv.refl _, fun f => ?_, fun f => ?_⟩
  · exact (lateAut4_trans_pairs f).trans
      (WP_U2.autTablesOf_choices _ _ _ _ (by rw [hlen]; exact f.isLt)).symm
  · have hnone : ∀ k : ℕ,
        (WP_U2.autTablesOf 4 41 lateTable4 (List.replicate 41 41)).spur k = none := by
      intro k
      unfold AutTables.spur
      have h1 : (List.replicate 41 41).toArray.getD k 41 = 41 := by
        rw [WP_U2.toArray_getD, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      change (if (List.replicate 41 41).toArray.getD k 41 < 41 then _ else none) = none
      simp only [h1, lt_irrefl, ite_false]
    rw [hnone]
    rfl

set_option maxRecDepth 100000 in
/-- The field `aut_eq` for `lateAut5.noSpur` from the index tables without spur targets. -/
theorem lateAut5_noSpur_tables (T : AutTables)
    (hT : T = WP_U2.autTablesOf 5 159 lateTable5 (List.replicate 159 159)) :
    ∃ e : lateAut5.noSpur.F ≃ Fin T.nF,
      (∀ f, (lateAut5.noSpur.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        T.choices (e f).val) ∧
      ∀ f, (lateAut5.noSpur.spurTo f).map (fun f' => (e f').val) = T.spur (e f).val := by
  subst hT
  have hlen : lateTable5.length = 159 := by decide
  refine ⟨Equiv.refl _, fun f => ?_, fun f => ?_⟩
  · exact (lateAut5_trans_pairs f).trans
      (WP_U2.autTablesOf_choices _ _ _ _ (by rw [hlen]; exact f.isLt)).symm
  · have hnone : ∀ k : ℕ,
        (WP_U2.autTablesOf 5 159 lateTable5 (List.replicate 159 159)).spur k = none := by
      intro k
      unfold AutTables.spur
      have h1 : (List.replicate 159 159).toArray.getD k 159 = 159 := by
        rw [WP_U2.toArray_getD, List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split <;> rfl
      change (if (List.replicate 159 159).toArray.getD k 159 < 159 then _ else none) = none
      simp only [h1, lt_irrefl, ite_false]
    rw [hnone]
    rfl

/-- The index tables of `TSPCheck` for window 4 without spurs are those of `WP_U2.autTablesOf`. -/
theorem lateAutTables4NoSpur_eq :
    lateAutTables4NoSpur = WP_U2.autTablesOf 4 41 lateTable4 (List.replicate 41 41) := rfl

/-- The index tables of `TSPCheck` for window 5 without spurs are those of `WP_U2.autTablesOf`. -/
theorem lateAutTables5NoSpur_eq :
    lateAutTables5NoSpur = WP_U2.autTablesOf 5 159 lateTable5 (List.replicate 159 159) := rfl

/-! ## The instances of milestone M5a -/

/-- The spur parameters of a rule without spurs: `d = 2`, `E = 1`, `k_e = 0`, no thresholds. -/
noncomputable def noSpurParams (G : StripGrid) (w : ℕ) (hw : 2 ≤ w) : SpurParams G w where
  d := 2
  d_pos := by norm_num
  d_le := hw
  E := 1
  E_lt := by norm_num
  ke := 0
  ke_le := by omega
  Nθ := 0
  θ := θFinal
  θ_pos := by unfold θFinal; norm_num
  θ_strictMono := by
    intro a ha b hb _
    simp only [Set.mem_Icc] at ha
    omega

/-- The classes of the CI instance: `h = hFinal`, 4 gap classes of equal probability and 6 height
classes of equal width. -/
noncomputable def ciGrid : StripGrid :=
  equalStripGrid hFinal WP_U2.hFinal_pos 4 6 (by norm_num) (by norm_num)

/-- **The CI instance** of milestone M5a (BLUEPRINT.md Section 7.2, row WP-U5): window 4, the
late-decision automaton without spurs, the grid `4 × 6` at the strip height `hFinal`, `m = 3`,
`T = 24` (`PROJECT/upper/spur/logs/values.log:16`, logged `0.8543848354913909`). -/
noncomputable def ciProblem : SpurProblem where
  G := ciGrid
  w := 4
  w_pos := by norm_num
  A := lateAut4.noSpur
  P := noSpurParams ciGrid 4 (by norm_num)
  sound := lateAut4_sound.noSpur _
  cost := kappaBar (equalSubGrid hFinal WP_U2.hFinal_pos 4 6 (by norm_num) (by norm_num) 3 24
    (by norm_num))

/-- The instance `TSPCheck.Upper.inst08544` describes `ciProblem`. -/
theorem represents_ci : Represents inst08544 ciProblem :=
  represents_equal inst08544 WP_U2.hFinal_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) lateAut4.noSpur (noSpurParams ciGrid 4 (by norm_num)) (lateAut4_sound.noSpur _)
    (by unfold hFinal; norm_num [inst08544]) rfl rfl rfl rfl rfl
    (lateAut4_noSpur_tables _ lateAutTables4NoSpur_eq) rfl rfl rfl rfl (by simp [inst08544])

/-- The classes of the instance `0.8437`: `h = hFinal`, 5 gap classes of equal probability and 7
height classes of equal width. -/
noncomputable def grid08437 : StripGrid :=
  equalStripGrid hFinal WP_U2.hFinal_pos 5 7 (by norm_num) (by norm_num)

/-- **The instance of `upper_08437`**: window 5, the late-decision automaton without spurs, the
grid `5 × 7` at the strip height `hFinal`, `m = 3`, `T = 12` (logged `0.843691176966452`,
`PROJECT/upper/cluster/results/bhh-ub-w5a_97e878d4_stdout.txt:11`). -/
noncomputable def p08437Problem : SpurProblem where
  G := grid08437
  w := 5
  w_pos := by norm_num
  A := lateAut5.noSpur
  P := noSpurParams grid08437 5 (by norm_num)
  sound := lateAut5_sound.noSpur _
  cost := kappaBar (equalSubGrid hFinal WP_U2.hFinal_pos 5 7 (by norm_num) (by norm_num) 3 12
    (by norm_num))

/-- The instance `TSPCheck.Upper.inst08437` describes `p08437Problem`. -/
theorem represents_08437 : Represents inst08437 p08437Problem :=
  represents_equal inst08437 WP_U2.hFinal_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) lateAut5.noSpur (noSpurParams grid08437 5 (by norm_num))
    (lateAut5_sound.noSpur _) (by unfold hFinal; norm_num [inst08437]) rfl rfl rfl rfl rfl
    (lateAut5_noSpur_tables _ lateAutTables5NoSpur_eq) rfl rfl rfl rfl (by simp [inst08437])

end TSPConstant
