/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Statements
import TSPConstant.Upper.EdgeBound
import TSPConstant.Upper.Tables
import TSPConstant.Upper.Spur.Forest
import TSPConstant.Upper.CertSound

/-!
# The problem of Theorem 9.1(b)

Owned by WP-U2 (BLUEPRINT.md Sections 1.4 item 9 and 5.7). The statements of
`upper_of_final_table` and of `expectedTourLength_upper_of_final_table` are frozen (`check`
entries of `scripts/frozen.txt`). WP-U2 wrote the body of `finalProblem`; since the integration of
batch 2 it is frozen by a `print` entry, together with the definitions that it names
(`equalStripGrid`, `equalSubGrid`, `finalGrid`, `finalSub`, `finalParams`, the tables
`lateLabels5`, `lateTable5`, `lateSpur5`, the automaton `lateAut5` and the builders
`WP_U2.labOfList` to `WP_U2.autOfTables`), and `lateAut5_sound` has a `check` entry, so every
number and table entry of Theorem 9.1(b) is guarded (INTERFACE_PROBLEMS.md, sections
"Integration of batch 2" and "Orchestrator, 2026-11-29 (after INTEGRATION_2.md)"). The module
imports `Upper/Tables` (the automaton `lateAut5`), `Upper/EdgeBound` (Lemma 9.6) and
`Upper/CertSound` (the sub-class edges `subEdgeSurv`, `subCount` of `Represents`); in
`Upper/Statements` it would close an import cycle.

* `equalStripGrid`, `equalSubGrid`: the classes and sub-classes of Section 9.2 in the form that
  `Represents` fixes: `N_g` gap classes of equal probability, `q_a = -log(1 - a/N_g)/h`, `N_y`
  height classes of equal width, `t_b = b h/N_y`, and the sub-classes of paper:3150-3153.
* `finalGrid`, `finalSub`, `finalParams`, `finalProblem`: the parameters of Theorem 9.1(b)
  (paper:3050-3053).
* `upper_of_final_table` (frozen, form M5b-H) and its eventual form
  `expectedTourLength_upper_of_final_table` (INTERFACE_PROBLEMS.md, FIX item 3), both from
  `expectedTourLength_div_sqrt_le_of_cert` (Theorem 9.11, WP-U6) and `kappaBar_isEdgeBound`
  (Lemma 9.6, WP-U1).
* `represents_finalProblem_of_aut`, `represents_finalProblem`, `represents_finalProblem_of_tables`:
  an integer instance with the parameters of Theorem 9.1(b) and the tables of `lateAut5` describes
  `finalProblem` (`Represents`, `Upper/CertSound`).
-/

namespace TSPConstant

open MeasureTheory Set

noncomputable section

/-- The classes of Section 9.2 with `Ng` gap classes of equal probability and `Ny` height classes
of equal width (paper:3150): `q_a = -log(1 - a/Ng)/h` and `t_b = b h/Ny`, the form that
`Represents` (`Upper/CertSound`) fixes. -/
def equalStripGrid (h : ℝ) (hh : 0 < h) (Ng Ny : ℕ) (hNg : 0 < Ng) (hNy : 0 < Ny) : StripGrid where
  h := h
  h_pos := hh
  Ng := Ng
  Ny := Ny
  Ng_pos := hNg
  Ny_pos := hNy
  q a := -Real.log (1 - ((a : ℕ) : ℝ) / Ng) / h
  q_first := by simp
  q_strictMono := by
    intro a b hab
    have hN : (0 : ℝ) < Ng := by exact_mod_cast hNg
    have hb : ((b : ℕ) : ℝ) < Ng := by exact_mod_cast b.isLt
    have hab' : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
    have h1 : 0 < 1 - ((b : ℕ) : ℝ) / Ng := by
      rw [sub_pos, div_lt_one hN]; exact hb
    have h2 : 1 - ((b : ℕ) : ℝ) / Ng < 1 - ((a : ℕ) : ℝ) / Ng := by
      have := div_lt_div_of_pos_right hab' hN
      linarith
    have h3 := Real.log_lt_log h1 h2
    exact div_lt_div_of_pos_right (by linarith) hh
  t b := ((b : ℕ) : ℝ) * h / Ny
  t_first := by simp
  t_last := by
    have hN : (Ny : ℝ) ≠ 0 := by exact_mod_cast hNy.ne'
    simp [Fin.val_last]
    field_simp
  t_strictMono := by
    intro a b hab
    have hN : (0 : ℝ) < Ny := by exact_mod_cast hNy
    have hab' : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast hab
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hab' hh) hN

namespace WP_U2

/-- The survival value `e^{-h q_{a,0}}` of the first sub-class edge is `1 - a/Ng`. -/
lemma subEdgeSurv_zero {Ng m T a : ℕ} : subEdgeSurv Ng m T a 0 = 1 - (a : ℝ) / Ng := by
  unfold subEdgeSurv; split_ifs <;> simp

/-- The survival value at the last sub-class edge is `1 - (a + 1)/Ng` for a bounded class and `0`
for the last class. -/
lemma subEdgeSurv_count {Ng m T a : ℕ} (hm : 0 < m) (ha : a < Ng) :
    subEdgeSurv Ng m T a (subCount Ng m T a) =
      if a + 1 < Ng then 1 - ((a : ℝ) + 1) / Ng else 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hN : (Ng : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt ha).ne'
  unfold subEdgeSurv subCount
  by_cases h1 : a + 1 < Ng
  · simp only [h1, true_or, ite_true]
    field_simp
    ring
  · have hlast : a + 1 = Ng := by omega
    have hcast : (a : ℝ) + 1 = Ng := by exact_mod_cast hlast
    by_cases hT : T = 0
    · simp only [h1, hT, or_true, ite_true, ite_false]
      rw [hcast, div_self hN]
      field_simp
      ring
    · have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT
      simp only [h1, hT, or_false, ite_false]
      rw [div_self hT']
      ring

/-- The survival values of the sub-class edges decrease from `0` to `subCount`. -/
lemma subEdgeSurv_anti {Ng m T a : ℕ} (ha : a < Ng) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ subCount Ng m T a) : subEdgeSurv Ng m T a j ≤ subEdgeSurv Ng m T a i := by
  have hN : (0 : ℝ) < Ng := by exact_mod_cast Nat.zero_lt_of_lt ha
  have hsa : 0 ≤ 1 - (a : ℝ) / Ng := by
    have : (a : ℝ) < Ng := by exact_mod_cast ha
    rw [sub_nonneg, div_le_one hN]; exact this.le
  have hij' : (i : ℝ) ≤ j := by exact_mod_cast hij
  unfold subEdgeSurv
  split_ifs with h1
  · have hc : 0 ≤ (1 - (a : ℝ) / Ng) - (1 - ((a : ℝ) + 1) / Ng) := by
      have : (a : ℝ) / Ng ≤ ((a : ℝ) + 1) / Ng := by gcongr; linarith
      linarith
    have : ((1 - (a : ℝ) / Ng) - (1 - ((a : ℝ) + 1) / Ng)) * i / m ≤
        ((1 - (a : ℝ) / Ng) - (1 - ((a : ℝ) + 1) / Ng)) * j / m := by
      gcongr
    linarith
  · have hT : T ≠ 0 := by tauto
    have hjT : j ≤ T := by unfold subCount at hj; rw [ite_eq_right h1] at hj; exact hj
    have hT' : (0 : ℝ) < T := by exact_mod_cast Nat.pos_of_ne_zero hT
    have hjT' : (j : ℝ) ≤ T := by exact_mod_cast hjT
    have h0 : 0 ≤ 1 - (j : ℝ) / T := by rw [sub_nonneg, div_le_one hT']; exact hjT'
    have hle : 1 - (j : ℝ) / T ≤ 1 - (i : ℝ) / T := by
      have : (i : ℝ) / T ≤ (j : ℝ) / T := by gcongr
      linarith
    have := pow_le_pow_left₀ h0 hle 3
    exact mul_le_mul_of_nonneg_left this hsa

/-- A value lies in one of the intervals `(S (i + 1), S i]`, `i < n`, of an antitone sequence if
and only if it lies in `(S n, S 0]`. -/
lemma exists_Ioc_iff {S : ℕ → ℝ} {n : ℕ} (hS : ∀ i j, i ≤ j → j ≤ n → S j ≤ S i) (y : ℝ) :
    (∃ i : Fin n, S (i.val + 1) < y ∧ y ≤ S i.val) ↔ S n < y ∧ y ≤ S 0 := by
  constructor
  · rintro ⟨i, h1, h2⟩
    exact ⟨lt_of_le_of_lt (hS (i.val + 1) n i.isLt le_rfl) h1,
      h2.trans (hS 0 i.val (Nat.zero_le _) i.isLt.le)⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ j, S j < y := ⟨n, h1⟩
    classical
    set j := Nat.find hex with hjdef
    have hjn : j ≤ n := Nat.find_min' hex h1
    have hjy : S j < y := Nat.find_spec hex
    have hj0 : j ≠ 0 := by
      intro h; rw [h] at hjy; linarith
    refine ⟨⟨j - 1, by omega⟩, ?_, ?_⟩
    · have : j - 1 + 1 = j := by omega
      simpa [this] using hjy
    · have := Nat.find_min hex (show j - 1 < j by omega)
      exact not_lt.mp this

/-- `q ≤ x` for `q = -log s / h` in terms of the survival value `e^{-hx}`. -/
lemma div_le_iff_exp {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x : ℝ) :
    -Real.log s / h ≤ x ↔ Real.exp (-(h * x)) ≤ s := by
  rw [div_le_iff₀ hh, ← Real.le_log_iff_exp_le hs]
  constructor <;> intro <;> linarith [mul_comm x h]

/-- `x < q` for `q = -log s / h` in terms of the survival value `e^{-hx}`. -/
lemma lt_div_iff_exp {h s : ℝ} (hh : 0 < h) (hs : 0 < s) (x : ℝ) :
    x < -Real.log s / h ↔ s < Real.exp (-(h * x)) := by
  rw [lt_div_iff₀ hh, ← Real.log_lt_iff_lt_exp hs]
  constructor <;> intro <;> linarith [mul_comm x h]

end WP_U2

open WP_U2

/-- The sub-classes of paper:3150-3153 on the classes of `equalStripGrid`: a bounded gap class,
and the last class when `T = 0`, is cut into `m` pieces of equal probability, the last class
for `T ≥ 1` at the survival values `(1 - a/Ng)(1 - j/T)^3`; every height class into `m` intervals
of equal length. The pieces are the sets of `Represents` (`Upper/CertSound`). -/
def equalSubGrid (h : ℝ) (hh : 0 < h) (Ng Ny : ℕ) (hNg : 0 < Ng) (hNy : 0 < Ny) (m T : ℕ)
    (hm : 0 < m) : SubGrid (equalStripGrid h hh Ng Ny hNg hNy) where
  nSub a := subCount Ng m T a
  nSub_pos a := by
    unfold subCount
    split_ifs with h1
    · exact hm
    · exact Nat.pos_of_ne_zero (by tauto)
  subSet a i := {x : ℝ | 0 ≤ x ∧ subEdgeSurv Ng m T a (i.val + 1) < Real.exp (-(h * x)) ∧
    Real.exp (-(h * x)) ≤ subEdgeSurv Ng m T a i.val}
  subSet_measurable a i := by
    simp_rw [Set.ofPred_and]
    refine (measurableSet_le measurable_const measurable_id).inter
      ((measurableSet_lt measurable_const ?_).inter (measurableSet_le ?_ measurable_const)) <;>
    fun_prop
  subSet_disjoint a := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro x ⟨_, hi1, hi2⟩ ⟨_, hj1, hj2⟩
    have hS : ∀ k l, k ≤ l → l ≤ subCount Ng m T a →
        subEdgeSurv Ng m T a l ≤ subEdgeSurv Ng m T a k := fun k l hkl hl =>
      subEdgeSurv_anti a.isLt hkl hl
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
    · have := hS (i.val + 1) j.val hlt j.isLt.le
      linarith
    · have := hS (j.val + 1) i.val hlt i.isLt.le
      linarith
  subSet_union a := by
    have hS : ∀ k l, k ≤ l → l ≤ subCount Ng m T a →
        subEdgeSurv Ng m T a l ≤ subEdgeSurv Ng m T a k := fun k l hkl hl =>
      subEdgeSurv_anti a.isLt hkl hl
    have hN : (0 : ℝ) < Ng := by exact_mod_cast hNg
    have ha : ((a : ℕ) : ℝ) < Ng := by exact_mod_cast a.isLt
    have hsa : 0 < 1 - ((a : ℕ) : ℝ) / Ng := by rw [sub_pos, div_lt_one hN]; exact ha
    ext x
    simp only [mem_iUnion, mem_ofPred_eq]
    have ha' : (a : ℕ) < Ng := a.isLt
    have hq : ∀ y : ℝ, (equalStripGrid h hh Ng Ny hNg hNy).q a ≤ y ↔
        Real.exp (-(h * y)) ≤ 1 - ((a : ℕ) : ℝ) / Ng := fun y => div_le_iff_exp hh hsa y
    have hq0 : 0 ≤ (equalStripGrid h hh Ng Ny hNg hNy).q a := by
      change 0 ≤ -Real.log (1 - ((a : ℕ) : ℝ) / Ng) / h
      have : Real.log (1 - ((a : ℕ) : ℝ) / Ng) ≤ 0 :=
        Real.log_nonpos hsa.le (by have : 0 ≤ ((a : ℕ) : ℝ) / Ng := by positivity
                                   linarith)
      exact div_nonneg (by linarith) hh.le
    have hiff : x ∈ (equalStripGrid h hh Ng Ny hNg hNy).gapSet a ↔
        (if (a : ℕ) + 1 < Ng then 1 - (((a : ℕ) : ℝ) + 1) / Ng else 0) < Real.exp (-(h * x)) ∧
          Real.exp (-(h * x)) ≤ 1 - ((a : ℕ) : ℝ) / Ng := by
      unfold StripGrid.gapSet
      by_cases h1 : (a : ℕ) + 1 < Ng
      · have h1' : (a : ℕ) + 1 < (equalStripGrid h hh Ng Ny hNg hNy).Ng := h1
        rw [dite_eq_left h1', ite_eq_left h1]
        have hs1 : 0 < 1 - (((a : ℕ) : ℝ) + 1) / Ng := by
          have : ((a : ℕ) : ℝ) + 1 < Ng := by exact_mod_cast h1
          rw [sub_pos, div_lt_one hN]; exact this
        have hq1 : x < (equalStripGrid h hh Ng Ny hNg hNy).q ⟨(a : ℕ) + 1, h1'⟩ ↔
            1 - (((a : ℕ) : ℝ) + 1) / Ng < Real.exp (-(h * x)) := by
          change x < -Real.log (1 - (((a : ℕ) + 1 : ℕ) : ℝ) / Ng) / h ↔ _
          push_cast
          exact lt_div_iff_exp hh hs1 x
        rw [mem_Ico, hq, hq1, and_comm]
      · have h1' : ¬ (a : ℕ) + 1 < (equalStripGrid h hh Ng Ny hNg hNy).Ng := h1
        rw [dite_eq_right h1', ite_eq_right h1, mem_Ici, hq]
        exact ⟨fun hx => ⟨Real.exp_pos _, hx⟩, fun hx => hx.2⟩
    constructor
    · rintro ⟨i, _, hi1, hi2⟩
      have hx := (exists_Ioc_iff hS (Real.exp (-(h * x)))).mp ⟨i, hi1, hi2⟩
      rw [subEdgeSurv_count (T := T) hm ha', subEdgeSurv_zero] at hx
      exact hiff.mpr hx
    · intro hx
      have hx' := hiff.mp hx
      have hx0 : 0 ≤ x := hq0.trans ((hq x).mpr hx'.2)
      rw [← subEdgeSurv_count (T := T) hm ha', ← subEdgeSurv_zero (m := m) (T := T)] at hx'
      obtain ⟨i, hi1, hi2⟩ := (exists_Ioc_iff hS (Real.exp (-(h * x)))).mpr hx'
      exact ⟨i, hx0, hi1, hi2⟩
  m := m
  m_pos := hm

/-- `h > 0` for the strip height of Theorem 9.1(b). -/
lemma WP_U2.hFinal_pos : 0 < hFinal := by unfold hFinal; positivity

/-- The classes of Theorem 9.1(b): `h = hFinal`, 6 gap classes of equal probability and 8 height
classes of equal width. -/
def finalGrid : StripGrid := equalStripGrid hFinal WP_U2.hFinal_pos 6 8 (by norm_num) (by norm_num)

/-- The sub-classes of Theorem 9.1(b): `m = 3` and `T = 12` (paper:3150-3153). -/
def finalSub : SubGrid finalGrid :=
  equalSubGrid hFinal WP_U2.hFinal_pos 6 8 (by norm_num) (by norm_num) 3 12 (by norm_num)

/-- The spur parameters of Theorem 9.1(b): `d = 2`, `E = 1`, `k_e = 2` and the `N_θ = 256`
thresholds `θ_j = 1/10 + j/100`. -/
def finalParams : SpurParams finalGrid 5 where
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

/-- The problem of Theorem 9.1(b): `w = 5`, `h = hFinal = 629397181890197 / 2^48`, the grid
`6 × 8`, `m = 3`, `T = 12`, `d = 2`, `E = 1`, `k_e = 2`, `θ_j = θFinal j = 1/10 + j/100`,
`N_θ = 256`, `cost := kappaBar finalSub` and `sound := by decide` (`lateAut5_sound`). -/
noncomputable def finalProblem : SpurProblem where
  G := finalGrid
  w := 5
  w_pos := by norm_num
  A := lateAut5
  P := finalParams
  sound := lateAut5_sound
  cost := kappaBar finalSub

/-- Theorem 9.1(b) in hypothesis form, eventual version (O'Keefe's form of an upper bound): a table
on the states of `finalProblem` with the certificate inequality (9.3) for `g = 0.8355996` gives
`E L_n / √n ≤ 0.8355996 + ε` for all large `n`. -/
theorem expectedTourLength_upper_of_final_table
    (hV : ∃ V : finalProblem.State → ℝ, ∀ s, finalProblem.certOp V s ≤ V s + 8355996 / 10 ^ 7) :
    ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ 8355996 / 10 ^ 7 + ε := by
  obtain ⟨V, hV⟩ := hV
  exact expectedTourLength_div_sqrt_le_of_cert finalProblem (kappaBar_isEdgeBound finalSub) V _ hV

/-- Theorem 9.1(b) in hypothesis form (form M5b-H): a table on the states of `finalProblem` with
the certificate inequality (9.3) for `g = 0.8355996` gives `β ≤ 0.8355996`. -/
theorem upper_of_final_table
    (hV : ∃ V : finalProblem.State → ℝ, ∀ s, finalProblem.certOp V s ≤ V s + 8355996 / 10 ^ 7)
    (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : β ≤ 8355996 / 10 ^ 7 :=
  upper_of_table finalProblem (kappaBar_isEdgeBound finalSub) _ hV β hβ

/-- An integer instance with the parameters of Theorem 9.1(b) describes `finalProblem` once its
tables give the field `aut_eq` of `Represents`: every other field follows from the parameters. -/
theorem represents_finalProblem_of_aut (P : TSPCheck.Upper.UInst) (hw : P.aut.w = 5)
    (hhNum : P.hNum = 629397181890197) (hhExp : P.hExp = 48) (hNg : P.Ng = 6) (hNy : P.Ny = 8)
    (hm : P.m = 3) (hT : P.T = 12) (hd : P.d = 2) (hE : P.E = 1) (hke : P.ke = 2)
    (hNθ : P.Ntheta = 256) (hθ0 : P.theta0 = 1 / 10) (hθs : P.thetaStep = 1 / 100)
    (haut : ∃ e : finalProblem.A.F ≃ Fin P.aut.nF,
      (∀ f, (finalProblem.A.trans f).map
          (fun p => (p.1.map fun x => (x.1.1.val, x.1.2.val), (e p.2).val)) =
        P.aut.choices (e f).val) ∧
      ∀ f, (finalProblem.A.spurTo f).map (fun f' => (e f').val) = P.aut.spur (e f).val) :
    Represents P finalProblem where
  w_eq := hw.symm
  h_eq := by
    rw [hhNum, hhExp]
    change hFinal = _
    unfold hFinal
    norm_num
  Ng_eq := hNg.symm
  Ny_eq := hNy.symm
  q_eq _ := rfl
  t_eq _ := rfl
  cost_eq := ⟨finalSub, hm.symm, fun a => by rw [hNg, hm, hT]; rfl,
    fun a i => by rw [hNg, hm, hT]; rfl, rfl⟩
  aut_eq := haut
  d_eq := hd.symm
  E_eq := hE.symm
  ke_eq := hke.symm
  Ntheta_eq := hNθ.symm
  theta_eq j _ := by
    rw [hθ0, hθs]
    change θFinal j = _
    unfold θFinal
    push_cast
    ring

/-- An integer instance with the parameters of Theorem 9.1(b) whose automaton tables list the
choices of `lateTable5` and the spur targets of `lateSpur5` describes `finalProblem`. -/
theorem represents_finalProblem (P : TSPCheck.Upper.UInst) (hw : P.aut.w = 5)
    (hhNum : P.hNum = 629397181890197) (hhExp : P.hExp = 48) (hNg : P.Ng = 6) (hNy : P.Ny = 8)
    (hm : P.m = 3) (hT : P.T = 12) (hd : P.d = 2) (hE : P.E = 1) (hke : P.ke = 2)
    (hNθ : P.Ntheta = 256) (hθ0 : P.theta0 = 1 / 10) (hθs : P.thetaStep = 1 / 100)
    (hN : P.aut.nF = 159) (hch : ∀ f < 159, P.aut.choices f = lateTable5.getD f [])
    (hsp : ∀ (f : ℕ) (hf : f < 159),
      P.aut.spur f = (WP_U2.spurOfTable 159 lateSpur5 ⟨f, hf⟩).map Fin.val) :
    Represents P finalProblem :=
  represents_finalProblem_of_aut P hw hhNum hhExp hNg hNy hm hT hd hE hke hNθ hθ0 hθs
    (lateAut5_tables P.aut hN hch hsp)

/-- An integer instance with the parameters of Theorem 9.1(b) whose automaton tables are
`WP_U2.autTablesOf 5 159 lateTable5 lateSpur5` describes `finalProblem`. For tables defined in
`TSPCheck` by a copy of `autTablesOf` applied to copies of the two lists, `hTab` holds by `rfl`
(`lean_work/wp/WP-U2_files/aut_tables_for_TSPCheck.lean`). -/
theorem represents_finalProblem_of_tables (P : TSPCheck.Upper.UInst) (hw : P.aut.w = 5)
    (hhNum : P.hNum = 629397181890197) (hhExp : P.hExp = 48) (hNg : P.Ng = 6) (hNy : P.Ny = 8)
    (hm : P.m = 3) (hT : P.T = 12) (hd : P.d = 2) (hE : P.E = 1) (hke : P.ke = 2)
    (hNθ : P.Ntheta = 256) (hθ0 : P.theta0 = 1 / 10) (hθs : P.thetaStep = 1 / 100)
    (hTab : P.aut = WP_U2.autTablesOf 5 159 lateTable5 lateSpur5) :
    Represents P finalProblem :=
  represents_finalProblem_of_aut P hw hhNum hhExp hNg hNy hm hT hd hE hke hNθ hθ0 hθs
    (lateAut5_tables_of_eq P.aut hTab)

end

end TSPConstant
