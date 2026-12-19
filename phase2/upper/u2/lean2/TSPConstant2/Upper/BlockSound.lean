/-
Phase-2 library, task L2 (8 December 2026): the general soundness theorem of a check with spurs
whose state sums read the next-state values from blocks. Copied from the task B5 prototype
`lean_plan/proto/BlockSound.lean` (7 December 2026), which was written but never elaborated.
The proof is the proof of `TSPConstant.certOp_le_of_certifySpur` (phase-1
`TSPConstant/Upper/Spur/TablesSound.lean:65-232`) with the table read through a block `blk c` at
the offset `Lc c` and the state values given by an arbitrary function `rv`.
Phase 1 is the case `blk c = Vt`, `Lc c = c % NL`, `rv t c' = rd32 Vt (c' F + t)`; the U2 check is
the case `blk c = gatherNext … (c % NL)`, `Lc c = 0`, `rv t c' = rd32 Vst (lpos lay (digits c') t)`.
-/
import TSPConstant.Upper.Spur.TablesSound

open MeasureTheory Set Real Filter

namespace TSPConstant2

open TSPConstant TSPCheck TSPCheck.Upper TSPConstant.WP_U5 TSPConstant.WP_U6b

/-- **General soundness of a check with spurs.** If every state sum of the phase-1 hot loop,
evaluated on a block `blk c` that holds the values `rv` of the next states, is at most
`P (rv f c + G)`, then the table `V s = rv (e s.1) (cIdx s.2) / 10^E` satisfies (9.3) with the bound
`G / 10^E` at every state. -/
theorem certOp_le_of_blockBound (Q : SpurProblem) (P : UInst) (hP : Represents P Q)
    (hok0 : setupSOk P = true) (rv : ℕ → ℕ → ℕ) (blk : ℕ → ByteArray) (Lc : ℕ → ℕ) (G : ℕ)
    (hblk : ∀ c < (setupInst P).NC, ∀ ab < P.Ng * P.Ny, ∀ t < P.aut.nF,
      rd32 (blk c) ((Lc c * (P.Ng * P.Ny) + ab) * P.aut.nF + t) =
        rv t (c % (setupInst P).NL * (P.Ng * P.Ny) + ab))
    (hchk : ∀ c < (setupInst P).NC, ∀ f < P.aut.nF,
      stateSumS (setupSInst P) { prepCfg (setupInst P) c with L := Lc c }
        (rowsOfCfg (setupSInst P) c) (blk c) f ≤ P.Ng * P.Ny * (rv f c + G)) :
    ∃ V : Q.State → ℝ, ∀ s, Q.certOp V s ≤ V s + (G : ℝ) / 10 ^ P.scaleExp := by
  have hok1 := hok0
  simp only [setupSOk, Bool.and_eq_true, decide_eq_true_eq] at hok1
  obtain ⟨⟨⟨⟨⟨⟨hsetup, hd⟩, hE⟩, -⟩, hθ0⟩, hθs⟩, hsd⟩ := hok1
  obtain ⟨hw2, hNg0, hNy0, hm0, hok, hshape⟩ := setupOk_spec hsetup
  set S := setupSInst P with hSdef
  set I := setupInst P with hI
  have hSI : S.I = I := rfl
  obtain ⟨e, he, hsp⟩ := hP.aut_eq
  obtain ⟨Sg, hS, hc⟩ := eqSub_of hP
  have hw := hP.w_eq
  have hNg := hP.Ng_eq
  have hNy := hP.Ny_eq
  set E := P.scaleExp
  have hS10 : (0 : ℝ) < 10 ^ E := by positivity
  have hw2' : 2 ≤ Q.w := by rw [hw]; exact hw2
  set V : Q.State → ℝ := fun s => (rv (e s.1) (cIdx Q P.Ng P.Ny s.2) : ℝ) / 10 ^ E with hV
  refine ⟨V, fun s => ?_⟩
  obtain ⟨f, c⟩ := s
  set ci := cIdx Q P.Ng P.Ny c with hci
  have hciNC : ci < I.NC := by
    have := cIdx_lt hNg hNy c
    change ci < P.Ny * (P.Ng * P.Ny) ^ (P.aut.w - 2) * (P.Ng * P.Ny)
    rw [← hw]
    calc ci < P.Ny * (P.Ng * P.Ny) ^ (Q.w - 1) := this
      _ = P.Ny * (P.Ng * P.Ny) ^ (Q.w - 2) * (P.Ng * P.Ny) := by
        rw [show Q.w - 1 = Q.w - 2 + 1 by omega, pow_succ]; ring
  set cf : Cfg := { prepCfg I ci with L := Lc ci } with hcf
  set rc := rowsOfCfg S ci
  have hNgR : (Q.G.Ng : ℝ) = P.Ng := by exact_mod_cast hNg
  have hNyR : (Q.G.Ny : ℝ) = P.Ny := by exact_mod_cast hNy
  -- the minimum over the choices of a frontier state
  have hbest : ∀ (g : Q.A.F) (a : Fin Q.G.Ng) (b : Fin Q.G.Ny),
      Q.bestValue V g c a b ≤ (minCand I cf (blk ci) (e g) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E := by
    intro g a b
    have hlt := chPtr_lt e he g
    obtain ⟨q, hq1, hq2, hq3⟩ := minCand_spec I cf (blk ci) (e g) ((a : ℕ) * P.Ny + b) hlt
    obtain ⟨p, hp, hp1, hp2⟩ := exists_choice e he g hq1 hq2
    have hqn : q < I.nch :=
      lt_of_lt_of_le hq2 (getD_le_foldl_max P.aut.chPtr ((e g : ℕ) + 1))
    have hcost := choiceCost_le hP hok hS hc hshape c a b hqn p.1 hp1
    have hnext := cIdx_next hNg hNy hw2' c a b
    have hab : (a : ℕ) * P.Ny + b < P.Ng * P.Ny := by
      have : (a : ℕ) < P.Ng := hNg ▸ a.isLt
      have : (b : ℕ) < P.Ny := hNy ▸ b.isLt
      nlinarith
    have h1 := hblk ci hciNC ((a : ℕ) * P.Ny + b) hab (P.aut.chNext.getD q 0)
      (by rw [← hp2]; exact (e p.2).isLt)
    have hread : rd32 (blk ci) ((cf.L * I.P + ((a : ℕ) * P.Ny + b)) * I.F + I.chNext.getD q 0) =
        rv (e p.2) (cIdx Q P.Ng P.Ny (Q.nextConfig c a b)) := by
      have h2 : ci % I.NL * (P.Ng * P.Ny) + ((a : ℕ) * P.Ny + b) =
          cIdx Q P.Ng P.Ny (Q.nextConfig c a b) := by
        rw [hnext]; simp only [I, setupInst]; rw [hw]; ring
      have h3 : (cf.L * I.P + ((a : ℕ) * P.Ny + b)) * I.F + I.chNext.getD q 0 =
          (Lc ci * (P.Ng * P.Ny) + ((a : ℕ) * P.Ny + b)) * P.aut.nF + P.aut.chNext.getD q 0 := rfl
      rw [h3, h1, h2, hp2]
    unfold SpurProblem.bestValue
    refine (listMin_le' _ _ _ p hp).trans ?_
    rw [hq3]
    unfold candAt
    rw [hread]
    push_cast
    rw [add_div]
    exact add_le_add (by exact_mod_cast hcost) le_rfl
  -- the rows of the configuration
  have hrc : ∀ a : Fin Q.G.Ng, rc.getD a 0 =
      rowOfDigits P.Ng P.Ny P.ke (cfgDigits Q c).toArray a := by
    intro a
    have hdec : decodeList ci S.I.rad = cfgDigits Q c := by
      rw [show S.I.rad = radList P.Ng P.Ny Q.w by rw [hw]; rfl]
      exact decode_cIdx hNg hNy c
    simp only [rc, rowsOfCfg, hdec]
    exact getD_map_range _ (by rw [hSI]; change (a : ℕ) < P.Ng; exact hNg ▸ a.isLt) _
  -- the term of one class pair
  have hterm : ∀ (a : Fin Q.G.Ng) (b : Fin Q.G.Ny), Q.term V (f, c) a b ≤
      (termS S cf rc (blk ci) (e f) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E := by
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
    have hspur : P.aut.spur (e f) = some (S.spur.getD (e f) S.I.F) := by
      have ht' : P.aut.spurTo.getD (e f) P.aut.nF < P.aut.nF := ht
      unfold AutTables.spur
      simp only [ht', ↓reduceIte]
      rfl
    rw [← hsp f] at hspur
    obtain ⟨f', hf', hef'⟩ := Option.map_eq_some_iff.mp hspur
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
  have hstate := hchk ci hciNC (e f) (e f).isLt
  rw [stateSumS_eq] at hstate
  unfold SpurProblem.certOp
  calc ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, Q.G.pGap a * Q.G.pHeight b * Q.term V (f, c) a b
      ≤ ∑ a : Fin Q.G.Ng, ∑ b : Fin Q.G.Ny, 1 / ((P.Ng * P.Ny : ℕ) : ℝ) *
          ((termS S cf rc (blk ci) (e f) ((a : ℕ) * P.Ny + b) : ℝ) / 10 ^ E) := by
        refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        rw [pGap_eq_inv (eqGrid_of hP), pHeight_eq_inv hP, hNgR, hNyR]
        have h1 : (1 : ℝ) / P.Ng * (1 / P.Ny) = 1 / ((P.Ng * P.Ny : ℕ) : ℝ) := by
          push_cast; field_simp
        rw [h1]
        exact mul_le_mul_of_nonneg_left (hterm a b) (by positivity)
    _ = 1 / ((P.Ng * P.Ny : ℕ) : ℝ) * ((∑ ab ∈ Finset.range (P.Ng * P.Ny),
          (termS S cf rc (blk ci) (e f) ab : ℝ)) / 10 ^ E) := by
        rw [Finset.sum_div, Finset.mul_sum]
        have := sum_fin_fin Q.G.Ng Q.G.Ny (fun x => 1 / ((P.Ng * P.Ny : ℕ) : ℝ) *
          ((termS S cf rc (blk ci) (e f) x : ℝ) / 10 ^ E))
        rw [← hNg, ← hNy]
        rw [← hNg, ← hNy] at this
        exact this
    _ ≤ V (f, c) + (G : ℝ) / 10 ^ E := by
        have hP0 : (0 : ℝ) < ((P.Ng * P.Ny : ℕ) : ℝ) := by
          have : 0 < P.Ng * P.Ny := Nat.mul_pos hNg0 hNy0
          exact_mod_cast this
        have h1 : (∑ ab ∈ Finset.range (P.Ng * P.Ny), (termS S cf rc (blk ci) (e f) ab : ℝ)) ≤
            ((P.Ng * P.Ny : ℕ) : ℝ) * ((rv (e f) ci : ℝ) + G) := by
          have := hstate
          exact_mod_cast this
        have h2 : (∑ ab ∈ Finset.range (P.Ng * P.Ny), (termS S cf rc (blk ci) (e f) ab : ℝ)) /
            ((P.Ng * P.Ny : ℕ) : ℝ) ≤ (rv (e f) ci : ℝ) + G := by
          rw [div_le_iff₀ hP0]; linarith
        calc 1 / ((P.Ng * P.Ny : ℕ) : ℝ) * ((∑ ab ∈ Finset.range (P.Ng * P.Ny),
              (termS S cf rc (blk ci) (e f) ab : ℝ)) / 10 ^ E)
            = ((∑ ab ∈ Finset.range (P.Ng * P.Ny), (termS S cf rc (blk ci) (e f) ab : ℝ)) /
                ((P.Ng * P.Ny : ℕ) : ℝ)) / 10 ^ E := by ring
          _ ≤ ((rv (e f) ci : ℝ) + G) / 10 ^ E := div_le_div_of_nonneg_right h2 hS10.le
          _ = _ := by rw [add_div]

end TSPConstant2
