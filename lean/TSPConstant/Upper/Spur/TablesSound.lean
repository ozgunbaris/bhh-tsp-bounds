/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.TablesSound.Check
import TSPConstant.Upper.CertSound.NoSpur


/-!
# Soundness of the spur tables and of the check with spurs

Owned by WP-U6b (BLUEPRINT.md Sections 4.3 and 5.7): the check `TSPCheck.Upper.certifySpur` with
the spur rows of (9.5) and the rule with spurs of Definition 9.15 (`d = 2`, `E = 1`) is sound:
`certOp_le_of_certifySpur` gives a table with the certificate inequality (9.3) at every state, and
with Theorem 9.11 (`expectedTourLength_div_sqrt_le_of_cert`, WP-U6a) the eventual form
`expectedTourLength_le_of_certifySpur` and `upper_of_certifySpur`. The frozen `certify` of WP-U5
returns `false` for `k_e > 0`, so `certOp_le_of_certify` does not cover spur instances; this
module gives the same statement for `certifySpur`. The instances: `spurSmallProblem` with
`represents_08489` (window 4, `3 × 8`) and `represents_08356` for `finalProblem` (Theorem 9.1(b)).
Helper modules: `TablesSound/Area.lean` (Lemma 9.14), `TablesSound/Data.lean` (class data and
rows), `TablesSound/Check.lean` (row entries, `Θ_J`, the term with spurs, loops).
-/

open MeasureTheory Set Real Filter

namespace TSPConstant

open TSPCheck.Upper

namespace WP_U6b

open TSPCheck TSPCheck.Upper WP_U5

variable {P : UInst} {Q : SpurProblem}

/-- The term of (9.3) is at most the value of the rule without spur (`J = 0`). -/
lemma term_le_best (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) :
    Q.term V s a b ≤ Q.bestValue V s.1 s.2 a b := by
  rcases hs : Q.A.spurTo s.1 with _ | f'
  · simp only [SpurProblem.term, hs]; exact le_rfl
  rcases hr : Q.rowOf s.2 a with _ | ρ
  · simp only [SpurProblem.term, hs, hr]; exact le_rfl
  simp only [SpurProblem.term, hs, hr]
  refine (Finset.inf'_le_iff _).mpr ⟨0, by simp, le_of_eq ?_⟩
  simp [SpurParams.RJ, SpurParams.ThetaJ]

/-- The term of (9.3) in the spur case is at most its value at every threshold index. -/
lemma term_le_J (V : Q.State → ℝ) (s : Q.State) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny) {f' : Q.A.F}
    {ρ : Row Q.G} (hs : Q.A.spurTo s.1 = some f') (hr : Q.rowOf s.2 a = some ρ) {J : ℕ}
    (hJ : J ≤ Q.P.Nθ) :
    Q.term V s a b ≤ (1 - Q.P.RJ ρ J) * Q.bestValue V s.1 s.2 a b +
      Q.P.RJ ρ J * Q.bestValue V f' s.2 a b + Q.P.ThetaJ ρ J := by
  simp only [SpurProblem.term, hs, hr]
  exact (Finset.inf'_le_iff _).mpr ⟨J, Finset.mem_range.mpr (by omega), le_rfl⟩

end WP_U6b

open WP_U5 WP_U6b in
/-- **Soundness of the check with spurs** (Theorem 9.11 with Definition 9.15 for `d = 2`,
`E = 1`): a passed `certifySpur` gives a table `V` with the certificate inequality (9.3) at every
state. The table is `V s = rd32 Vt (cIdx s.2 · F + e s.1) / 10^E` for the table `Vt` of the value
iteration with spurs. For a class pair whose state allows a spur and whose configuration has a
row, the term of the check bounds `(1 - R_J) A + R_J B + Θ_J` for the threshold index `J` that
the checker picks (`spurTerm_le`), and otherwise the minimum `A` over the choices of `f`. -/
theorem certOp_le_of_certifySpur (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (sweeps tasks gNum : ℕ) (h : certifySpur P sweeps tasks gNum = true) :
    ∃ V : Q.State → ℝ, ∀ s, Q.certOp V s ≤ V s + (gNum : ℝ) / 10 ^ P.scaleExp := by
  unfold certifySpur at h
  split_ifs at h with hok0
  simp only at h
  have hok1 := hok0
  simp only [setupSOk, Bool.and_eq_true, decide_eq_true_eq] at hok1
  obtain ⟨⟨⟨⟨⟨⟨hsetup, hd⟩, hE⟩, -⟩, hθ0⟩, hθs⟩, hsd⟩ := hok1
  obtain ⟨hw2, hNg0, hNy0, hm0, hok, hshape⟩ := setupOk_spec hsetup
  set S := setupSInst P with hSdef
  set I := setupInst P with hI
  have hSI : S.I = I := rfl
  set Vt := iterateS S sweeps tasks
  have hchk := checkParS_spec S Vt gNum tasks h
  obtain ⟨e, he, hsp⟩ := hP.aut_eq
  obtain ⟨Sg, hS, hc⟩ := eqSub_of hP
  have hw := hP.w_eq
  have hNg := hP.Ng_eq
  have hNy := hP.Ny_eq
  set E := P.scaleExp
  have hS10 : (0 : ℝ) < 10 ^ E := by positivity
  have hw2' : 2 ≤ Q.w := by rw [hw]; exact hw2
  set V : Q.State → ℝ := fun s => (rd32 Vt (cIdx Q P.Ng P.Ny s.2 * P.aut.nF + e s.1) : ℝ) / 10 ^ E
    with hV
  refine ⟨V, fun s => ?_⟩
  obtain ⟨f, c⟩ := s
  set cf := prepCfg I (cIdx Q P.Ng P.Ny c)
  set rc := rowsOfCfg S (cIdx Q P.Ng P.Ny c)
  have hcL : cf.L = cIdx Q P.Ng P.Ny c % I.NL := (prepCfg_spec hP c).2.2
  have hNgR : (Q.G.Ng : ℝ) = P.Ng := by exact_mod_cast hNg
  have hNyR : (Q.G.Ny : ℝ) = P.Ny := by exact_mod_cast hNy
  -- the minimum over the choices of a frontier state
  have hbest : ∀ (g : Q.A.F) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny),
      Q.bestValue V g c a b ≤ (minCand I cf Vt (e g) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E := by
    intro g a b
    have hlt := chPtr_lt e he g
    obtain ⟨q, hq1, hq2, hq3⟩ := minCand_spec I cf Vt (e g) ((a : ℕ) * P.Ny + b) hlt
    obtain ⟨p, hp, hp1, hp2⟩ := exists_choice e he g hq1 hq2
    have hqn : q < I.nch :=
      lt_of_lt_of_le hq2 (getD_le_foldl_max P.aut.chPtr ((e g : ℕ) + 1))
    have hcost := choiceCost_le hP hok hS hc hshape c a b hqn p.1 hp1
    have hnext := cIdx_next hNg hNy hw2' c a b
    unfold SpurProblem.bestValue
    refine (listMin_le' _ _ _ p hp).trans ?_
    rw [hq3]
    unfold candAt
    rw [show (cf.L * I.P + ((a : ℕ) * P.Ny + b)) * I.F + I.chNext.getD q 0 =
        cIdx Q P.Ng P.Ny (Q.nextConfig c a b) * P.aut.nF + e p.2 by
      rw [hcL, hnext, hp2]
      show _ = _
      simp only [I, setupInst]
      rw [hw]
      ring]
    push_cast
    rw [add_div]
    exact add_le_add (by exact_mod_cast hcost) le_rfl
  -- the rows of the configuration
  have hrc : ∀ a : Fin Q.G.Ng, rc.getD a 0 =
      rowOfDigits P.Ng P.Ny P.ke (cfgDigits Q c).toArray a := by
    intro a
    have hdec : decodeList (cIdx Q P.Ng P.Ny c) S.I.rad = cfgDigits Q c := by
      rw [show S.I.rad = radList P.Ng P.Ny Q.w by rw [hw]; rfl]
      exact decode_cIdx hNg hNy c
    simp only [rc, rowsOfCfg, hdec]
    exact getD_map_range _ (by rw [hSI]; change (a : ℕ) < P.Ng; exact hNg ▸ a.isLt) _
  -- the term of one class pair
  have hterm : ∀ (a : Fin Q.G.Ng) (b : Fin Q.G.Ny), Q.term V (f, c) a b ≤
      (termS S cf rc Vt (e f) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E := by
    intro a b
    have hbN : (b : ℕ) < P.Ny := hNy ▸ b.isLt
    have hdiv : ((a : ℕ) * P.Ny + b) / S.I.Ny = a := by
      change ((a : ℕ) * P.Ny + b) / P.Ny = a
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hbN, zero_add]
    have hT0 := (term_le_best V (f, c) a b).trans (hbest f a b)
    unfold termS
    simp only
    rw [hdiv, hrc a]
    split_ifs with hcond
    swap
    · rw [hSI]; exact hT0
    obtain ⟨ht, hr⟩ := hcond
    -- the spur target
    have hspur : P.aut.spur (e f) = some (S.spur.getD (e f) S.I.F) := by
      have ht' : P.aut.spurTo.getD (e f) P.aut.nF < P.aut.nF := ht
      unfold AutTables.spur
      simp only [ht', ↓reduceIte]
      rfl
    rw [← hsp f] at hspur
    obtain ⟨f', hf', hef'⟩ := Option.map_eq_some_iff.mp hspur
    -- the row
    obtain ⟨ρ, hρ, e1, g1, g2, hρe, he1, hdir, hg1, hg2, hg1l, hg2l, he0, hbl, hcode⟩ :=
      rowOf_spec hP hd hE hw2' c a hr
    have hrt := rowTable_getD (P := P) (spurData P) he1 hg1l hg2l hbl
        (fun h0 => hdir ((dirN_spec hP ρ.b ρ.b).1.mp h0)) he0
    have hflat : ∀ J, J ≤ P.Ntheta →
        S.rtR.getD ((rowOfDigits P.Ng P.Ny P.ke (cfgDigits Q c).toArray a - 1) * (S.Nth + 1) + J)
          0 = ((rowEntries (spurData P) P e1 g1 g2 ρ.b).getD J (0, 0)).1 ∧
        S.rtC.getD ((rowOfDigits P.Ng P.Ny P.ke (cfgDigits Q c).toArray a - 1) * (S.Nth + 1) + J)
          0 = ((rowEntries (spurData P) P e1 g1 g2 ρ.b).getD J (0, 0)).2 := by
      intro J hJ
      rw [hcode, ← hrt]
      have hlt := rowCode_lt (P := P) he1 hg1l hg2l hbl
      exact ⟨flat_getD_fst _ _ _ _ (by omega) (by simpa [rowTable] using hlt),
        flat_getD_snd _ _ _ _ (by omega) (by simpa [rowTable] using hlt)⟩
    rw [← hef', hSI]
    have hNθ : Q.P.Nθ = P.Ntheta := hP.Ntheta_eq
    refine spurTerm_le (thetaScaled P) P.Ntheta _ _ _ _ _ hS10 (hbest f a b) (hbest f' a b)
      (R := Q.P.RJ ρ) (θ := Q.P.θ) (Θ := Q.P.ThetaJ ρ) (st := (P.thetaStep : ℝ))
      (fun J hJ1 hJ => by
        rw [(hflat J hJ).1, (hflat J hJ).2]
        exact rowEntries_sound hP hsd hθ0 hθs ρ hρe he1 hdir hg1 hg2 J hJ1 hJ)
      (fun J => RJ_mem Q.P ρ J)
      (fun J hJ1 hJ => by
        rw [theta_eq_of hP (Finset.mem_Icc.mpr ⟨hJ1, hJ⟩)]
        exact thetaScaled_ge hJ)
      (fun J hJ1 hJ => thetaJ_eq Q.P ρ (θ0 := (P.theta0 : ℝ)) (fun j hj => by
          rw [hNθ] at hj; exact hP.theta_eq j hj) hJ1 (by rw [hNθ]; exact hJ))
      (term_le_best V (f, c) a b)
      (fun J _ hJ => term_le_J V (f, c) a b hf' hρ (by rw [hNθ]; exact hJ))
  -- the sum over the class pairs
  have hstate := hchk (cIdx Q P.Ng P.Ny c) (by
      have := cIdx_lt hNg hNy c
      change cIdx Q P.Ng P.Ny c < P.Ny * (P.Ng * P.Ny) ^ (P.aut.w - 2) * (P.Ng * P.Ny)
      rw [← hw]
      calc cIdx Q P.Ng P.Ny c < P.Ny * (P.Ng * P.Ny) ^ (Q.w - 1) := this
        _ = P.Ny * (P.Ng * P.Ny) ^ (Q.w - 2) * (P.Ng * P.Ny) := by
          rw [show Q.w - 1 = Q.w - 2 + 1 by omega, pow_succ]; ring)
    (e f) (e f).isLt
  rw [stateSumS_eq] at hstate
  unfold SpurProblem.certOp
  calc ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, Q.G.pGap a * Q.G.pHeight b * Q.term V (f, c) a b
      ≤ ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, 1 / ((P.Ng * P.Ny : ℕ) : ℝ) *
          ((termS S cf rc Vt (e f) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [pGap_eq_inv (eqGrid_of hP), pHeight_eq_inv hP, hNgR, hNyR]
        have h1 : (1 : ℝ) / P.Ng * (1 / P.Ny) = 1 / ((P.Ng * P.Ny : ℕ) : ℝ) := by
          push_cast; field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hterm a b) (by positivity)
    _ = 1 / ((P.Ng * P.Ny : ℕ) : ℝ) * ((∑ ab ∈ Finset.range (P.Ng * P.Ny),
          (termS S cf rc Vt (e f) ab : ℝ)) / 10 ^ E) := by
        rw [Finset.sum_div, Finset.mul_sum]
        have := sum_fin_fin Q.G.Ng Q.G.Ny (fun x => 1 / ((P.Ng * P.Ny : ℕ) : ℝ) *
          ((termS S cf rc Vt (e f) x : ℝ) / 10 ^ E))
        rw [← hNg, ← hNy]
        rw [← hNg, ← hNy] at this
        exact this
    _ ≤ V (f, c) + (gNum : ℝ) / 10 ^ E := by
        have hP0 : (0 : ℝ) < ((P.Ng * P.Ny : ℕ) : ℝ) := by
          have : 0 < P.Ng * P.Ny := Nat.mul_pos hNg0 hNy0
          exact_mod_cast this
        have h1 : (∑ ab ∈ Finset.range (P.Ng * P.Ny), (termS S cf rc Vt (e f) ab : ℝ)) ≤
            ((P.Ng * P.Ny : ℕ) : ℝ) * ((rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) +
              gNum) := by
          have := hstate
          exact_mod_cast this
        have h2 : (∑ ab ∈ Finset.range (P.Ng * P.Ny), (termS S cf rc Vt (e f) ab : ℝ)) /
            ((P.Ng * P.Ny : ℕ) : ℝ) ≤
              (rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) + gNum := by
          rw [div_le_iff₀ hP0]; linarith
        calc 1 / ((P.Ng * P.Ny : ℕ) : ℝ) * ((∑ ab ∈ Finset.range (P.Ng * P.Ny),
              (termS S cf rc Vt (e f) ab : ℝ)) / 10 ^ E)
            = ((∑ ab ∈ Finset.range (P.Ng * P.Ny), (termS S cf rc Vt (e f) ab : ℝ)) /
                ((P.Ng * P.Ny : ℕ) : ℝ)) / 10 ^ E := by ring
          _ ≤ ((rd32 Vt (cIdx Q P.Ng P.Ny c * P.aut.nF + e f) : ℝ) + gNum) / 10 ^ E :=
            div_le_div_of_nonneg_right h2 hS10.le
          _ = _ := by rw [add_div]

/-- **Theorem 9.11 for a passed check with spurs**, eventual form: `E L_n / √n ≤ g + ε` for all
large `n`, with `g = gNum / 10^E`. Uses `expectedTourLength_div_sqrt_le_of_cert` (Theorem 9.11,
WP-U6a). -/
theorem expectedTourLength_le_of_certifySpur (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (sweeps tasks gNum : ℕ) (h : certifySpur P sweeps tasks gNum = true) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      BHHBounds.expectedTourLength n / Real.sqrt (n : ℝ) ≤ (gNum : ℝ) / 10 ^ P.scaleExp + ε := by
  obtain ⟨V, hV⟩ := certOp_le_of_certifySpur Q P hP sweeps tasks gNum h
  obtain ⟨S, -, -, -, hc⟩ := hP.cost_eq
  exact expectedTourLength_div_sqrt_le_of_cert Q (hc ▸ kappaBar_isEdgeBound S) V _ hV

/-- `β ≤ gNum / 10^E` for a passed check with spurs. -/
theorem upper_of_certifySpur (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (sweeps tasks gNum : ℕ) (h : certifySpur P sweeps tasks gNum = true) (β : ℝ)
    (hβ : BHHBounds.IsBHHConstant β) : β ≤ (gNum : ℝ) / 10 ^ P.scaleExp :=
  le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (BHHBounds.expectedTourLength_div_sqrt_tendsto hβ)
      (expectedTourLength_le_of_certifySpur Q P hP sweeps tasks gNum h ε hε)

/-! ## The instances with spurs -/

noncomputable section

/-- The classes of the small spur instance: `h = hFinal`, 3 gap classes of equal probability and 8
height classes of equal width. -/
def spurSmallGrid : StripGrid :=
  equalStripGrid hFinal WP_U2.hFinal_pos 3 8 (by norm_num) (by norm_num)

/-- The spur parameters of the small spur instance: `d = 2`, `E = 1`, `k_e = 2` and the 256
thresholds `θ_j = 1/5 + j/100`. -/
def spurSmallParams : SpurParams spurSmallGrid 4 where
  d := 2
  d_pos := by norm_num
  d_le := by norm_num
  E := 1
  E_lt := by norm_num
  ke := 2
  ke_le := by decide
  Nθ := 256
  θ := fun j => 1 / 5 + (j : ℝ) / 100
  θ_pos := by norm_num
  θ_strictMono := by
    intro a _ b _ hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    simp only
    linarith

/-- **The small spur instance** (BLUEPRINT.md Section 7.2, row WP-U6): window 4, the
late-decision automaton with spurs, the grid `3 × 8` at the strip height `hFinal`, `m = 3`,
`T = 24` (`PROJECT/upper/spur/logs/values.log:31`, logged `0.8488231504650444`). -/
def spurSmallProblem : SpurProblem where
  G := spurSmallGrid
  w := 4
  w_pos := by norm_num
  A := lateAut4
  P := spurSmallParams
  sound := lateAut4_sound
  cost := kappaBar (equalSubGrid hFinal WP_U2.hFinal_pos 3 8 (by norm_num) (by norm_num) 3 24
    (by norm_num))

end

/-- The instance `TSPCheck.Upper.inst08489` describes `spurSmallProblem`. -/
theorem represents_08489 : Represents inst08489 spurSmallProblem :=
  represents_equal inst08489 WP_U2.hFinal_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) lateAut4 spurSmallParams lateAut4_sound
    (by unfold hFinal; norm_num [inst08489]) rfl rfl rfl rfl rfl
    (lateAut4_tables_of_eq _ rfl) rfl rfl rfl rfl
    (fun j _ => by simp only [spurSmallParams, inst08489]; push_cast; ring)

set_option maxRecDepth 100000 in
/-- The instance `TSPCheck.Upper.inst08356` describes `finalProblem` (Theorem 9.1(b)). -/
theorem represents_08356 : Represents inst08356 finalProblem :=
  represents_finalProblem_of_tables inst08356 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by norm_num [inst08356]) (by norm_num [inst08356]) rfl

end TSPConstant
