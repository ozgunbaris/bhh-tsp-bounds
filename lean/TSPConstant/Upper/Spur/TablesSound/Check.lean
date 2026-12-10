/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.TablesSound.Data
import TSPConstant.Upper.Spur.Forest


/-!
# The entries of the spur rows, the term with spurs and the loops of the check

Helper module of WP-U6b (BLUEPRINT.md Section 5.7): `rowEntries_sound` (the entries of a row bound
`R_J` and `Δ Σ_{j<J} R_j` from below), `thetaJ_eq` (`Θ_J = R_J θ_J - Δ Σ_{j<J} R_j` for
`θ_j = θ_0 + jΔ`, summation by parts of (9.5)), `spurTerm_le` (the term of a class pair with
spurs), the loops of `checkParS`, the threshold table, the row `ρ(s, a)` of a state for `d = 2`,
`E = 1` (paper:3590-3599) and the lookup of the row table.
-/

open MeasureTheory Set Real Filter

namespace TSPConstant

set_option maxRecDepth 100000

namespace WP_U6b

open TSPCheck TSPCheck.Upper TSPCheck.Elem Elem WP_U5

local notation "vl" => DirArithModel.val

variable {P : UInst} {Q : SpurProblem}

/-! ## Rows -/

lemma cast_tsub_ge (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  rcases le_total b a with h | h
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
    have : (a : ℝ) ≤ b := by exact_mod_cast h
    linarith

lemma list_range_sum (f : ℕ → ℕ) (n : ℕ) :
    (((List.range n).map f).sum : ℝ) = ∑ i ∈ Finset.range n, (f i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, Nat.cast_add, ih]
    simp

/-- `S Δ = st.1 / st.2` for `stepNumDen`. -/
lemma stepNumDen_eq (hθs : 0 < P.thetaStep) :
    ((stepNumDen P).1 : ℝ) / (stepNumDen P).2 = (P.thetaStep : ℝ) * 10 ^ P.scaleExp := by
  unfold stepNumDen
  simp only
  set st : ℚ := P.thetaStep * ((10 ^ P.scaleExp : ℕ) : ℚ) with hst
  have hpos : 0 < st := by rw [hst]; positivity
  have hnum : 0 ≤ st.num := (Rat.num_pos.mpr hpos).le
  have e1 : ((st.num.toNat : ℕ) : ℝ) = (st.num : ℝ) := by
    have : ((st.num.toNat : ℕ) : ℤ) = st.num := Int.toNat_of_nonneg hnum
    exact_mod_cast this
  rw [e1, ← Rat.cast_def, hst]
  push_cast
  ring

/-- **The entries of a row.** For `1 ≤ J ≤ N_θ`: `Rlo_J / 2^30 ≤ R_J` and
`cum_J / S ≤ Δ Σ_{j < J} R_j`. -/
theorem rowEntries_sound (hP : Represents P Q) (hok : (spurData P).ok = true)
    (hθ0 : 0 < P.theta0) (hθs : 0 < P.thetaStep) (ρ : Row Q.G) {e g1 g2 : ℕ} (he : ρ.e = e)
    (he1 : e ≤ 1) (hb : Q.P.dir ρ.b ≠ 0) (hg1 : ∀ h0 : 0 < ρ.e + 1, (ρ.gaps ⟨0, h0⟩ : ℕ) = g1)
    (hg2 : ∀ h1 : 1 < ρ.e + 1, (ρ.gaps ⟨1, h1⟩ : ℕ) = g2) (J : ℕ) (_hJ1 : 1 ≤ J)
    (hJ : J ≤ P.Ntheta) :
    (((rowEntries (spurData P) P e g1 g2 ρ.b).getD J (0, 0)).1 : ℝ) / 2 ^ 30 ≤ Q.P.RJ ρ J ∧
    (((rowEntries (spurData P) P e g1 g2 ρ.b).getD J (0, 0)).2 : ℝ) / 10 ^ P.scaleExp ≤
      (P.thetaStep : ℝ) * ∑ j ∈ Finset.range J, Q.P.RJ ρ j := by
  have hrl : ∀ j ≤ P.Ntheta, ((Array.range (P.Ntheta + 1)).map fun J =>
      if J = 0 then 0 else rowRlo (spurData P) P e g1 g2 ρ.b J).getD j 0 =
      if j = 0 then 0 else rowRlo (spurData P) P e g1 g2 ρ.b j := by
    intro j hj; exact getD_map_range _ (by omega) _
  have hle : ∀ j ≤ P.Ntheta, ((((Array.range (P.Ntheta + 1)).map fun J =>
      if J = 0 then 0 else rowRlo (spurData P) P e g1 g2 ρ.b J).getD j 0 : ℕ) : ℝ) / 2 ^ 30 ≤
      Q.P.RJ ρ j := by
    intro j hj
    rw [hrl j hj]
    split_ifs with h0
    · simp [SpurParams.RJ, h0]
    · exact rowRlo_le hP hok hθ0 hθs ρ he he1 hb hg1 hg2 (by simp; omega)
  unfold rowEntries
  simp only
  rw [getD_map_range _ (by omega)]
  simp only
  refine ⟨?_, ?_⟩
  · exact hle J hJ
  · set rl := (Array.range (P.Ntheta + 1)).map fun J =>
      if J = 0 then 0 else rowRlo (spurData P) P e g1 g2 ρ.b J
    set st := stepNumDen P
    have hst2 : (0 : ℝ) < st.2 := by exact_mod_cast (Rat.den_pos _)
    have hsum : (((List.range J).map fun j => rl.getD j 0).sum : ℝ) / 2 ^ 30 ≤
        ∑ j ∈ Finset.range J, Q.P.RJ ρ j := by
      rw [list_range_sum, Finset.sum_div]
      exact Finset.sum_le_sum fun j hj => hle j (by simp at hj; omega)
    set Sn := ((List.range J).map fun j => rl.getD j 0).sum
    have hS : (0 : ℝ) < 10 ^ P.scaleExp := by positivity
    have hstep := stepNumDen_eq hθs
    have h1 := Nat.cast_div_le (α := ℝ) (m := Sn * st.1) (n := 2 ^ 30 * st.2)
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h1
    have e : (Sn : ℝ) * st.1 / (2 ^ 30 * st.2) =
        ((Sn : ℝ) / 2 ^ 30) * ((P.thetaStep : ℝ) * 10 ^ P.scaleExp) := by
      have hstep' : (st.1 : ℝ) / st.2 = (P.thetaStep : ℝ) * 10 ^ P.scaleExp := hstep
      have hst2' : (st.2 : ℝ) ≠ 0 := hst2.ne'
      rw [← hstep']; field_simp
    rw [div_le_iff₀ hS]
    calc ((Sn * st.1 / (2 ^ 30 * st.2) : ℕ) : ℝ) ≤ (Sn : ℝ) * st.1 / (2 ^ 30 * st.2) := h1
      _ = ((Sn : ℝ) / 2 ^ 30) * ((P.thetaStep : ℝ) * 10 ^ P.scaleExp) := e
      _ ≤ (∑ j ∈ Finset.range J, Q.P.RJ ρ j) * ((P.thetaStep : ℝ) * 10 ^ P.scaleExp) :=
        mul_le_mul_of_nonneg_right hsum (by
          have : (0 : ℝ) < P.thetaStep := by exact_mod_cast hθs
          positivity)
      _ = _ := by ring

/-- `Θ_J = R_J θ_J - Δ Σ_{j < J} R_j` for `θ_j = θ_0 + j Δ` (summation by parts). -/
theorem thetaJ_eq {G : StripGrid} {w : ℕ} (SP : SpurParams G w) (ρ : Row G) {θ0 st : ℝ}
    (hθ : ∀ j ∈ Finset.Icc 1 SP.Nθ, SP.θ j = θ0 + j * st) {J : ℕ} (hJ1 : 1 ≤ J)
    (hJ : J ≤ SP.Nθ) :
    SP.ThetaJ ρ J = SP.RJ ρ J * SP.θ J - st * ∑ j ∈ Finset.range J, SP.RJ ρ j := by
  have hR0 : SP.RJ ρ 0 = 0 := by simp [SpurParams.RJ]
  induction J, hJ1 using Nat.le_induction with
  | base => simp [SpurParams.ThetaJ, hR0]
  | succ n hn ih =>
    have ih' := ih (by omega)
    unfold SpurParams.ThetaJ at ih' ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih', Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel]
    rw [hθ (n + 1) (by simp; omega), hθ n (by simp; omega)]
    push_cast
    ring

/-! ## The term of a class pair -/

/-- **The term with spurs** at the scale `S`: if `T ≤ b_A ≤ A/S`, `b_B ≤ B/S` and
`T ≤ (1 - R_J) b_A + R_J b_B + Θ_J` for every `1 ≤ J ≤ N_θ`, then `T ≤ spurTerm / S`. -/
theorem spurTerm_le (thS : Array ℕ) (Nth : ℕ) (rtR rtC : Array ℕ) (base A B : ℕ) {S : ℝ}
    (hS : 0 < S) {bA bB : ℝ} (hA : bA ≤ A / S) (hB : bB ≤ B / S) {R θ Θ : ℕ → ℝ} {st : ℝ}
    (hrow : ∀ J, 1 ≤ J → J ≤ Nth → ((rtR.getD (base + J) 0 : ℕ) : ℝ) / 2 ^ 30 ≤ R J ∧
      ((rtC.getD (base + J) 0 : ℕ) : ℝ) / S ≤ st * ∑ j ∈ Finset.range J, R j)
    (hR01 : ∀ J, 0 ≤ R J ∧ R J ≤ 1)
    (hthS : ∀ J, 1 ≤ J → J ≤ Nth → θ J * S ≤ thS.getD J 0)
    (hΘ : ∀ J, 1 ≤ J → J ≤ Nth → Θ J = R J * θ J - st * ∑ j ∈ Finset.range J, R j)
    {T : ℝ} (hT : T ≤ bA) (hTJ : ∀ J, 1 ≤ J → J ≤ Nth → T ≤ (1 - R J) * bA + R J * bB + Θ J) :
    T ≤ (spurTerm thS Nth rtR rtC base A B : ℝ) / S := by
  unfold spurTerm
  simp only
  split_ifs with hBA hJ
  · obtain ⟨hJ1, hJN, htD⟩ := hJ
    set J := chooseJ thS Nth (A - B)
    set tJ := thS.getD J 0
    set r1 := rtR.getD (base + J) 0
    set r2 := rtC.getD (base + J) 0
    obtain ⟨hr1, hr2⟩ := hrow J hJ1 hJN
    obtain ⟨hR0, hR1⟩ := hR01 J
    have hD : ((A - B : ℕ) : ℝ) = (A : ℝ) - B := Nat.cast_sub hBA.le
    have hDt : ((A - B - tJ : ℕ) : ℝ) = (A : ℝ) - B - tJ := by
      rw [Nat.cast_sub htD, hD]
    have hθt := hthS J hJ1 hJN
    have hn1 := Nat.cast_div_le (α := ℝ) (m := r1 * (A - B - tJ)) (n := 2 ^ 30)
    push_cast at hn1
    rw [hDt] at hn1
    have hX : 0 ≤ (A : ℝ) - B - tJ := by rw [← hDt]; positivity
    have key : R J * ((A : ℝ) - B - θ J * S) ≥ (r1 : ℝ) / 2 ^ 30 * ((A : ℝ) - B - tJ) := by
      have h1 : (A : ℝ) - B - tJ ≤ (A : ℝ) - B - θ J * S := by linarith
      calc (r1 : ℝ) / 2 ^ 30 * ((A : ℝ) - B - tJ) ≤ R J * ((A : ℝ) - B - tJ) :=
            mul_le_mul_of_nonneg_right hr1 hX
        _ ≤ R J * ((A : ℝ) - B - θ J * S) := mul_le_mul_of_nonneg_left h1 hR0
    have hsub := cast_tsub_ge (A - r1 * (A - B - tJ) / 2 ^ 30) r2
    have hsub2 := cast_tsub_ge A (r1 * (A - B - tJ) / 2 ^ 30)
    have hT2 := hTJ J hJ1 hJN
    rw [hΘ J hJ1 hJN] at hT2
    rw [le_div_iff₀ hS]
    have e1 : (1 - R J) * bA * S ≤ (1 - R J) * A := by
      have := mul_le_mul_of_nonneg_left hA (by linarith : 0 ≤ 1 - R J)
      rw [le_div_iff₀ hS] at hA
      nlinarith
    have e2 : R J * bB * S ≤ R J * B := by
      rw [le_div_iff₀ hS] at hB
      nlinarith
    have e3 : st * (∑ j ∈ Finset.range J, R j) * S ≥ r2 := by
      rw [div_le_iff₀ hS] at hr2; linarith
    nlinarith
  · rw [le_div_iff₀ hS]; rw [le_div_iff₀ hS] at hA; nlinarith
  · rw [le_div_iff₀ hS]; rw [le_div_iff₀ hS] at hA; nlinarith

/-! ## The loops of the check -/

theorem sumABS_eq (S : SInst) (cf : Cfg) (rc : Array ℕ) (V : ByteArray) (f : ℕ) :
    ∀ n ab acc, sumABS S cf rc V f ab n acc =
      acc + ∑ x ∈ Finset.range n, termS S cf rc V f (ab + x)
  | 0, ab, acc => by simp [sumABS]
  | n + 1, ab, acc => by
    rw [sumABS, sumABS_eq S cf rc V f n (ab + 1), Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [Finset.sum_congr rfl fun x _ => show termS S cf rc V f (ab + 1 + x) =
      termS S cf rc V f (ab + (x + 1)) by rw [show ab + 1 + x = ab + (x + 1) by omega]]
    ring

theorem stateSumS_eq (S : SInst) (cf : Cfg) (rc : Array ℕ) (V : ByteArray) (f : ℕ) :
    stateSumS S cf rc V f = ∑ ab ∈ Finset.range S.I.P, termS S cf rc V f ab := by
  simp [stateSumS, sumABS_eq]

theorem checkFS_spec (S : SInst) (cf : Cfg) (rc : Array ℕ) (V : ByteArray) (G c : ℕ) :
    ∀ n f0, checkFS S cf rc V G c f0 n = true → ∀ f, f0 ≤ f → f < f0 + n →
      stateSumS S cf rc V f ≤ S.I.P * (rd32 V (c * S.I.F + f) + G)
  | 0, _, _, f, h1, h2 => by omega
  | n + 1, f0, h, f, h1, h2 => by
    rw [checkFS, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkFS_spec S cf rc V G c n (f0 + 1) h.2 f (by omega) (by omega)

theorem checkHiS_spec (S : SInst) (V : ByteArray) (G L : ℕ) :
    ∀ n hi0, checkHiS S V G L hi0 n = true → ∀ hi, hi0 ≤ hi → hi < hi0 + n →
      checkCfgS S V G (hi * S.I.NL + L) = true
  | 0, _, _, hi, h1, h2 => by omega
  | n + 1, hi0, h, hi, h1, h2 => by
    rw [checkHiS, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkHiS_spec S V G L n (hi0 + 1) h.2 hi (by omega) (by omega)

theorem checkLS_spec (S : SInst) (V : ByteArray) (G : ℕ) :
    ∀ n L0, checkLS S V G L0 n = true → ∀ L, L0 ≤ L → L < L0 + n →
      checkHiS S V G L 0 S.I.P = true
  | 0, _, _, L, h1, h2 => by omega
  | n + 1, L0, h, L, h1, h2 => by
    rw [checkLS, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with h3 | h3
    · subst h3; exact h.1
    · exact checkLS_spec S V G n (L0 + 1) h.2 L (by omega) (by omega)

/-- **The check with spurs in tasks** covers every state. -/
theorem checkParS_spec (S : SInst) (V : ByteArray) (G T : ℕ) (h : checkParS S V G T = true) :
    ∀ c < S.I.NL * S.I.P, ∀ f < S.I.F,
      stateSumS S (prepCfg S.I c) (rowsOfCfg S c) V f ≤
        S.I.P * (rd32 V (c * S.I.F + f) + G) := by
  intro c hc f hf
  have hNL : 0 < S.I.NL := by
    rcases Nat.eq_zero_or_pos S.I.NL with h0 | h0
    · rw [h0] at hc; simp at hc
    · exact h0
  unfold checkParS at h
  rw [List.all_eq_true] at h
  obtain ⟨t, ht, h1, h2⟩ := exists_chunk (T := max T 1) (by omega) (Nat.mod_lt c hNL)
  have hslice := h _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)
  simp only [Task.spawn] at hslice
  have hL := checkLS_spec S V G _ _ hslice (c % S.I.NL) h1 (by omega)
  have hhi := checkHiS_spec S V G (c % S.I.NL) S.I.P 0 hL (c / S.I.NL) (Nat.zero_le _) (by
    rw [Nat.zero_add, Nat.div_lt_iff_lt_mul hNL]; rw [Nat.mul_comm]; exact hc)
  rw [show c / S.I.NL * S.I.NL + c % S.I.NL = c from Nat.div_add_mod' c S.I.NL] at hhi
  unfold checkCfgS at hhi
  exact checkFS_spec S _ _ V G c S.I.F 0 hhi f (Nat.zero_le _) (by omega)

/-! ## Thresholds and rows of a state -/

/-- `θ_J S ≤ ⌈θ_J S⌉` for the entries of `thetaScaled`. -/
theorem thetaScaled_ge {J : ℕ} (hJ : J ≤ P.Ntheta) :
    ((P.theta0 + J * P.thetaStep : ℚ) : ℝ) * 10 ^ P.scaleExp ≤ (thetaScaled P).getD J 0 := by
  unfold thetaScaled
  rw [getD_map_range _ (by omega)]
  simp only
  set x : ℚ := (P.theta0 + J * P.thetaStep) * ((10 ^ P.scaleExp : ℕ) : ℚ) with hx
  have h1 := ceilDivI_ge x.num x.den_pos
  have h2 : ((ceilDivI x.num x.den : ℤ) : ℝ) ≤ ((ceilDivI x.num x.den).toNat : ℝ) := by
    exact_mod_cast Int.self_le_toNat _
  have h3 : ((P.theta0 + J * P.thetaStep : ℚ) : ℝ) * 10 ^ P.scaleExp = (x : ℝ) := by
    rw [hx]; push_cast; ring
  rw [h3, Rat.cast_def]
  exact h1.trans h2

lemma fin_congr' {n : ℕ} {β : Type*} (f : Fin n → β) {i j : ℕ} (hi : i < n) (hj : j < n)
    (h : i = j) : f ⟨i, hi⟩ = f ⟨j, hj⟩ := by subst h; rfl

/-- The directions of `dirN` and `SpurParams.dir`. -/
lemma dirN_spec (hP : Represents P Q) (x y : Fin Q.G.Ny) :
    (dirN P.Ny P.ke x = 0 ↔ Q.P.dir x = 0) ∧
      (dirN P.Ny P.ke x = dirN P.Ny P.ke y ↔ Q.P.dir x = Q.P.dir y) := by
  unfold dirN SpurParams.dir
  rw [← hP.ke_eq, ← hP.Ny_eq]
  constructor
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

/-- `ext` for `d = 2`, `E = 1`: `1` if `dir(y_1) ≠ dir(y_2)`, else `0`. -/
lemma ext_eq (hd : Q.P.d = 2) (hE : Q.P.E = 1) (c : Q.Config) (h0 : 0 < Q.w) (h1 : 1 < Q.w) :
    Q.ext c = if Q.P.dir (c.2 ⟨0, h0⟩) = Q.P.dir (c.2 ⟨1, h1⟩) then 0 else 1 := by
  unfold SpurProblem.ext
  split_ifs with heq
  · refine le_antisymm (Finset.sup_le fun e he => ?_) (Nat.zero_le _)
    obtain ⟨he1, hall⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp he
    rw [Finset.mem_range, hE] at he1
    by_contra hne
    have he' : e = 1 := by simp only [id] at hne; omega
    subst he'
    have := hall 1 (by simp)
    rw [fin_congr' c.2 _ h0 (show Q.P.d - 1 - 1 = 0 by omega),
      fin_congr' c.2 _ h1 (show Q.P.d - 1 = 1 by omega)] at this
    exact this heq
  · refine le_antisymm (Finset.sup_le fun e he => ?_) ?_
    · obtain ⟨he1, -⟩ := (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mp he
      rw [Finset.mem_range, hE] at he1
      simp only [id]; omega
    · refine Finset.le_sup (f := id)
        ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
        ⟨by rw [Finset.mem_range, hE]; omega, fun i hi => ?_⟩)
      have hi1 : i = 1 := by simp at hi; omega
      subst hi1
      rwa [fin_congr' c.2 _ h0 (show Q.P.d - 1 - 1 = 0 by omega),
        fin_congr' c.2 _ h1 (show Q.P.d - 1 = 1 by omega)]

/-- **The row of a state.** When the checker finds a row for the configuration `c` and the class
`a`, the row `ρ(s, a)` of the problem exists and has the index of the checker. -/
theorem rowOf_spec (hP : Represents P Q) (hd : P.d = 2) (hE : P.E = 1) (hw2 : 2 ≤ Q.w)
    (c : Q.Config) (a : Fin Q.G.Ng)
    (hr : 0 < rowOfDigits P.Ng P.Ny P.ke (cfgDigits Q c).toArray a) :
    ∃ ρ : Row Q.G, Q.rowOf c a = some ρ ∧ ∃ e g1 g2 : ℕ, ρ.e = e ∧ e ≤ 1 ∧
      Q.P.dir ρ.b ≠ 0 ∧ (∀ h0 : 0 < ρ.e + 1, (ρ.gaps ⟨0, h0⟩ : ℕ) = g1) ∧
      (∀ h1 : 1 < ρ.e + 1, (ρ.gaps ⟨1, h1⟩ : ℕ) = g2) ∧ g1 < P.Ng ∧ g2 < P.Ng ∧
      (e = 0 → g2 = 0) ∧ (ρ.b : ℕ) < P.Ny ∧
      rowOfDigits P.Ng P.Ny P.ke (cfgDigits Q c).toArray a - 1 =
        rowCode P.Ng P.Ny e g1 g2 ρ.b := by
  have hd' : Q.P.d = 2 := hP.d_eq.trans hd
  have hE' : Q.P.E = 1 := hP.E_eq.trans hE
  have h0 : 0 < Q.w := by omega
  have h1 : 1 < Q.w := by omega
  have hg0 : 0 < Q.w - 1 := by omega
  set y1 := c.2 ⟨0, h0⟩
  set y2 := c.2 ⟨1, h1⟩
  set g1 := c.1 ⟨0, hg0⟩
  have hdg0 : (cfgDigits Q c).toArray.getD 0 0 = (y1 : ℕ) := by
    rw [arr_getD]; simpa using cfgDigits_getD_y c (l := 0) h0
  have hdg1 : (cfgDigits Q c).toArray.getD 1 0 = (g1 : ℕ) := by
    rw [arr_getD]; simpa using cfgDigits_getD_g c (l := 0) hg0
  have hdg2 : (cfgDigits Q c).toArray.getD 2 0 = (y2 : ℕ) := by
    rw [arr_getD]; simpa using cfgDigits_getD_y c (l := 1) h1
  unfold rowOfDigits at hr ⊢
  simp only [hdg0, hdg1, hdg2] at hr ⊢
  have hdir2 : Q.P.dir y2 ≠ 0 := by
    intro h
    rw [ite_eq_left ((dirN_spec hP y2 y2).1.mpr h)] at hr
    exact absurd hr (lt_irrefl 0)
  have hdirN2 : dirN P.Ny P.ke y2 ≠ 0 := fun h => hdir2 ((dirN_spec hP y2 y2).1.mp h)
  rw [ite_eq_right hdirN2] at hr ⊢
  have hrow : Q.rowOf c a = some ⟨min (Q.ext c) Q.P.E, fun p => Q.gammaOf c a
      ⟨Q.P.d - 1 - p.val, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩, y2⟩ := by
    unfold SpurProblem.rowOf
    simp only
    rw [fin_congr' c.2 _ h1 (show Q.P.d - 1 = 1 by omega), ite_eq_right hdir2]
  refine ⟨_, hrow, ?_⟩
  have hext := ext_eq hd' hE' c h0 h1
  have hg1lt : (g1 : ℕ) < P.Ng := hP.Ng_eq ▸ g1.isLt
  have hy2lt : (y2 : ℕ) < P.Ny := hP.Ny_eq ▸ y2.isLt
  have hgam0 : ∀ h0' : 0 < min (Q.ext c) Q.P.E + 1, (Q.gammaOf c a
      ⟨Q.P.d - 1 - (⟨0, h0'⟩ : Fin _).val, by have := Q.P.d_le; have := Q.P.d_pos; omega⟩ : ℕ)
        = g1 := by
    intro h0'
    unfold SpurProblem.gammaOf
    split_ifs with hk
    · exfalso; simp only at hk; omega
    · simp only [g1]
      rw [fin_congr' c.1 _ hg0 (show Q.P.d - 1 - 0 - 1 = 0 by omega)]
  by_cases hsame : Q.P.dir y1 = Q.P.dir y2
  · have hN : dirN P.Ny P.ke y1 = dirN P.Ny P.ke y2 := (dirN_spec hP y1 y2).2.mpr hsame
    rw [ite_eq_left hN]
    rw [ite_eq_left hsame] at hext
    refine ⟨0, g1, 0, by simp [hext], by norm_num, hdir2, hgam0, fun h => ?_, hg1lt,
      by have := Q.G.Ng_pos; rw [← hP.Ng_eq]; exact this, fun _ => rfl, hy2lt, by simp⟩
    simp [hext] at h
  · have hN : dirN P.Ny P.ke y1 ≠ dirN P.Ny P.ke y2 := fun h =>
      hsame ((dirN_spec hP y1 y2).2.mp h)
    rw [ite_eq_right hN]
    rw [ite_eq_right hsame] at hext
    have hmin : min (Q.ext c) Q.P.E = 1 := by rw [hext, hE']; rfl
    have halt : (a : ℕ) < P.Ng := hP.Ng_eq ▸ a.isLt
    refine ⟨1, g1, a, hmin, le_rfl, hdir2, hgam0, fun h => ?_, hg1lt, halt,
      fun h => absurd h one_ne_zero, hy2lt, by simp⟩
    dsimp only
    unfold SpurProblem.gammaOf
    split_ifs with hk
    · rfl
    · exfalso; apply hk; simp only; omega

/-- The index of a row lies in the row table. -/
theorem rowCode_lt {e g1 g2 b : ℕ} (he : e ≤ 1) (hg1 : g1 < P.Ng) (hg2 : g2 < P.Ng)
    (hb : b < P.Ny) : rowCode P.Ng P.Ny e g1 g2 b < 2 * P.Ng * P.Ng * P.Ny := by
  unfold rowCode
  have h1 : (e * P.Ng + g2) * P.Ng + g1 < 2 * P.Ng * P.Ng := by
    have : e * P.Ng + g2 < 2 * P.Ng := by nlinarith
    nlinarith
  nlinarith

lemma divmod_flat {K r J : ℕ} (hJ : J < K) : (r * K + J) / K = r ∧ (r * K + J) % K = J := by
  have hK : 0 < K := by omega
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hK, Nat.div_eq_of_lt hJ, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hJ

/-- The flat array of the first entries of a row table. -/
lemma flat_getD_fst (rt : Array (Array (ℕ × ℕ))) (K r J : ℕ) (hJ : J < K) (hr : r < rt.size) :
    ((Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).1).getD
      (r * K + J) 0 = ((rt.getD r #[]).getD J (0, 0)).1 := by
  rw [getD_map_range _ (by nlinarith), (divmod_flat hJ).1, (divmod_flat hJ).2]

/-- The flat array of the second entries of a row table. -/
lemma flat_getD_snd (rt : Array (Array (ℕ × ℕ))) (K r J : ℕ) (hJ : J < K) (hr : r < rt.size) :
    ((Array.range (rt.size * K)).map fun i => ((rt.getD (i / K) #[]).getD (i % K) (0, 0)).2).getD
      (r * K + J) 0 = ((rt.getD r #[]).getD J (0, 0)).2 := by
  rw [getD_map_range _ (by nlinarith), (divmod_flat hJ).1, (divmod_flat hJ).2]

/-- The row table at the index of a row. -/
theorem rowTable_getD (sd : SpurData) {e g1 g2 b : ℕ} (he : e ≤ 1) (hg1 : g1 < P.Ng)
    (hg2 : g2 < P.Ng) (hb : b < P.Ny) (hdir : dirN P.Ny P.ke b ≠ 0) (he0 : e = 0 → g2 = 0) :
    (rowTable sd P).getD (rowCode P.Ng P.Ny e g1 g2 b) #[] = rowEntries sd P e g1 g2 b := by
  have hNy : 0 < P.Ny := by omega
  have hNg : 0 < P.Ng := by omega
  have hlt : rowCode P.Ng P.Ny e g1 g2 b < 2 * P.Ng * P.Ng * P.Ny := by
    unfold rowCode
    have h1 : (e * P.Ng + g2) * P.Ng + g1 < 2 * P.Ng * P.Ng := by
      have : e * P.Ng + g2 < 2 * P.Ng := by nlinarith
      nlinarith
    nlinarith
  unfold rowTable
  rw [getD_map_range _ hlt]
  simp only
  have hd : rowDigits P.Ng P.Ny (rowCode P.Ng P.Ny e g1 g2 b) = (e, g1, g2, b) := by
    unfold rowDigits rowCode
    have e1 : (((e * P.Ng + g2) * P.Ng + g1) * P.Ny + b) / P.Ny = (e * P.Ng + g2) * P.Ng + g1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNy, Nat.div_eq_of_lt hb, zero_add]
    have e2 : ((e * P.Ng + g2) * P.Ng + g1) / P.Ng = e * P.Ng + g2 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNg, Nat.div_eq_of_lt hg1, zero_add]
    have e3 : (e * P.Ng + g2) / P.Ng = e := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hNg, Nat.div_eq_of_lt hg2, zero_add]
    simp only [e1, e2, e3, Prod.mk.injEq]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hg1
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hg2
    · rw [Nat.add_comm, Nat.add_mul_mod_self_right]; exact Nat.mod_eq_of_lt hb
  rw [hd]
  simp only
  rw [ite_eq_right]
  rintro (h | ⟨h1, h2⟩)
  · exact hdir h
  · exact h2 (he0 h1)

end WP_U6b

end TSPConstant
