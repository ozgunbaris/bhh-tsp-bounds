/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Num.Model
import TSPConstant.Limit.Bounds
import TSPConstant.Limit.PairFacts
import TSPCheck.Lower.J
import TSPConstant.Cert.JSound.Cell
import TSPConstant.Cert.JSound.Row
import TSPConstant.Cert.JSound.Tail

/-!
# Soundness of the check of `J`

Frozen statement (BLUEPRINT.md Section 5.6, BC:133), owned by WP-N4: Proposition 5.3
(`prop:Jcells`, paper:672-702) with Lemma 5.2 (`lem:tail`). Checked row ranges that cover all rows
of a grid with at least one row bound `J`; the term `10^-20` is the part `ρ > 6` (paper:644-670).

The hypothesis `hM : 0 < g.M` is not in BC:133: without it the hypotheses hold for `K = 0` and a
grid with `M = 0`, and the conclusion `J_def kappa0 c0 ≤ 10^-20` is false
(`lean_work/wp/INTERFACE_PROBLEMS.md`, item 1).

The proof, for every model `DirArithModel` of the arithmetic:

1. `J_def κ₀ c₀` is the part `0 < ρ ≤ 6` plus the part `ρ > 6`, and the second part is at most
   `10^-20` (`WP_N4.tail_le`, Lemma 5.2, module `Cert/JSound/Tail`).
2. The part `0 < ρ ≤ 6` is the sum of the `M` rows `6 i / M < ρ ≤ 6 (i + 1) / M`
   (`WP_N4.rowInt`, `WP_N4.setIntegral_Ioc_six_eq`), grouped by the ranges of the shards
   (`WP_N4.sum_range_cut`).
3. A passed check of a range bounds its rows by the given bound (`WP_N4.rows_sound`), because
   each row bound of the code is at least the integral over the row (`WP_N4.rowHi_sound`): the
   real row bound `WP_N4.row_integral_le` (module `Cert/JSound/Row`) with the cell bounds of
   `WP_N4.cellHi_sound` (module `Cert/JSound/Cell`) and WP-N2a's `thetaHi_sound`.

The module imports no torus module: `Limit/PairFacts` (WP-T2) is torus-free.
-/

open MeasureTheory Set

namespace TSPConstant

namespace WP_N4

open TSPCheck

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "vl" => DirArithModel.val

/-- The part `6 i / M < ρ ≤ 6 (i + 1) / M` of the integral (5.4) at `κ₀`, `c₀`: row `i` of
Proposition 5.3. -/
noncomputable def rowInt (M i : ℕ) : ℝ :=
  ∫ ρ in Ioc (6 * i / M : ℝ) (6 * (i + 1) / M), 2 * Real.pi * ρ * Ew kappa0 c0 ρ

/-- **Soundness of `rowHi`** (Proposition 5.3, paper:686-701): the bound of row `i` is at least
the part of (5.4) over the row. -/
theorem rowHi_sound {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (g : JGrid) (hM : 0 < g.M)
    (hK : 0 < g.K) (i : ℕ) : Elem.Hi (J.rowHi κ c g i) (rowInt g.M i) := by
  have hκ0 := kappa0_pos
  have hκ1 := kappa0_lt_one
  have hc0 := c0_neg
  have hMr : (0 : ℝ) < g.M := by exact_mod_cast hM
  have hKr : (0 : ℝ) < g.K := by exact_mod_cast hK
  set x : ℝ := 6 * i / g.M with hx_def
  set y : ℝ := 6 * (i + 1) / g.M with hy_def
  have hx0 : 0 ≤ x := by positivity
  have hxy : x ≤ y := by
    rw [hx_def, hy_def]
    gcongr
    linarith
  have hy0 : 0 ≤ y := hx0.trans hxy
  -- the row ends and `a(ρ)` at the ends
  have hr0 : Elem.Lo (Elem.divNatLo (Elem.cDn ((6 * i : ℕ) : ℤ) 0) g.M : α × Bool) x :=
    (lo_frac (α := α) (6 * i) hM).mono (by rw [hx_def]; push_cast; rfl)
  have hr1 : Elem.Hi (Elem.divNatHi (Elem.cUp ((6 * (i + 1) : ℕ) : ℤ) 0) g.M : α × Bool) y :=
    (hi_frac (α := α) (6 * (i + 1)) g.M).mono (by rw [hy_def]; push_cast; rfl)
  have lk : Elem.Lo (Elem.chk κ) kappa0 := hκ ▸ Elem.lo_chk κ
  have uk : Elem.Hi (Elem.chk κ) kappa0 := hκ ▸ Elem.hi_chk κ
  have lmc : Elem.Lo (Elem.negB (Elem.chk c)) (-c0) := hc ▸ Elem.lo_neg (Elem.hi_chk c)
  have umc : Elem.Hi (Elem.negB (Elem.chk c)) (-c0) := hc ▸ Elem.hi_neg (Elem.lo_chk c)
  have ha0 := Elem.lo_div (Elem.lo_add hr0 lmc) uk (by linarith) hκ0
  have ha1 := Elem.hi_div (Elem.hi_add hr1 umc) lk (by linarith)
  have ha0' : Elem.Lo _ (aJ kappa0 c0 x) := ha0.mono (by unfold aJ; rw [sub_eq_add_neg])
  have ha1' : Elem.Hi _ (aJ kappa0 c0 y) := ha1.mono (by unfold aJ; rw [sub_eq_add_neg])
  have hax0 : 0 ≤ aJ kappa0 c0 x := (WP_T2.aJ_pos hκ0 hc0 hx0).le
  -- the weights
  have hsq := Elem.hi_sub (Elem.hi_mul hr1 hr1 hy0 hy0) (Elem.lo_mul hr0 hr0 hx0 hx0)
  have hcu := Elem.hi_sub (Elem.hi_mul hr1 (Elem.hi_mul hr1 hr1 hy0 hy0) hy0 (by positivity))
    (Elem.lo_mul hr0 (Elem.lo_mul hr0 hr0 hx0 hx0) hx0 (by positivity))
  have hsq0 : 0 ≤ y * y - x * x := by nlinarith
  have hcu0 : 0 ≤ y * (y * y) - x * (x * x) := by nlinarith
  have htp := Elem.hi_mul ((Elem.hi_cUp (α := α) 2 0).mono (by norm_num : (2 : ℝ) ≤ _))
    Elem.piHi_sound (by norm_num) Real.pi_pos.le
  have h2pk : 0 ≤ 2 * Real.pi * kappa0 := mul_nonneg (by positivity) hκ0.le
  have hw1 := Elem.hi_mul (Elem.hi_mul htp uk (by positivity) hκ0.le) hsq h2pk hsq0
  have hmc0 : 0 ≤ -c0 * (y * y - x * x) := mul_nonneg (by linarith) hsq0
  have hW2in : 0 ≤ (y * (y * y) - x * (x * x)) / 3 + -c0 * (y * y - x * x) * (1 / 2) :=
    add_nonneg (div_nonneg hcu0 (by norm_num)) (mul_nonneg hmc0 (by norm_num))
  have hw2 := Elem.hi_mul htp (Elem.hi_add (Elem.hi_divNat hcu hcu0 3)
    (Elem.hi_mul (Elem.hi_mul umc hsq (by linarith) hsq0) hi_half hmc0 (by norm_num)))
    (by positivity) hW2in
  have hth := Elem.thetaHi_sound ha0' hax0
  -- the columns
  set f : ℕ → α × Bool := fun jj => J.cellHi
    (Elem.divLo (Elem.addLo (Elem.divNatLo (Elem.cDn ((6 * i : ℕ) : ℤ) 0) g.M)
      (Elem.negB (Elem.chk c))) (Elem.chk κ))
    (Elem.divHi (Elem.addHi (Elem.divNatHi (Elem.cUp ((6 * (i + 1) : ℕ) : ℤ) 0) g.M)
      (Elem.negB (Elem.chk c))) (Elem.chk κ))
    (Elem.divNatLo (Elem.cDn ((6 * i : ℕ) : ℤ) 0) g.M)
    (Elem.divNatHi (Elem.cUp ((6 * (i + 1) : ℕ) : ℤ) 0) g.M) g.K jj with hf
  set gg : ℕ → ℝ := fun jj => if (f jj).2 then vl (f jj).1 else 1 with hgg
  have hcell : ∀ ρ ∈ Icc x y, ∀ jj < g.K,
      ∀ s ∈ Icc (aJ kappa0 c0 ρ * jj / g.K) (aJ kappa0 c0 ρ * (jj + 1) / g.K),
      GJ s (aJ kappa0 c0 ρ - s) ρ ≤ gg jj := by
    intro ρ hρ jj hjj s hs
    have hρ0 : 0 ≤ ρ := hx0.trans hρ.1
    have ha : 0 ≤ aJ kappa0 c0 ρ := (WP_T2.aJ_pos hκ0 hc0 hρ0).le
    have hs0 : 0 ≤ s := le_trans (by positivity) hs.1
    have hsa : s ≤ aJ kappa0 c0 ρ := by
      refine hs.2.trans ?_
      rw [mul_div_assoc]
      refine mul_le_of_le_one_right ha ((div_le_one hKr).mpr ?_)
      exact_mod_cast hjj
    by_cases hfl : (f jj).2 = true
    · have h := cellHi_sound hκ0 hc0 hx0 hr0 hr1 ha0' ha1' hjj hρ hs hfl
      simp only [hgg, hfl, ↓reduceIte]
      exact h.2
    · simp only [hgg, hfl, Bool.false_eq_true, ↓reduceIte]
      exact WP_T2.GJ_le_one hs0 (by linarith) ρ
  have hgg0 : ∀ jj < g.K, 0 ≤ gg jj := by
    intro jj hjj
    have hxx : x ∈ Icc x y := ⟨le_rfl, hxy⟩
    have hs : aJ kappa0 c0 x * jj / g.K ∈
        Icc (aJ kappa0 c0 x * jj / g.K) (aJ kappa0 c0 x * (jj + 1) / g.K) :=
      ⟨le_rfl, by gcongr; linarith⟩
    refine le_trans ?_ (hcell x hxx jj hjj _ hs)
    refine WP_T2.GJ_nonneg (by positivity) ?_ x
    rw [sub_nonneg, mul_div_assoc]
    refine mul_le_of_le_one_right hax0 ((div_le_one hKr).mpr ?_)
    exact_mod_cast hjj.le
  have hgs : Elem.Hi (DirArith.sumUp f 0 g.K) (∑ k ∈ Finset.range g.K, gg (0 + k)) := by
    intro h
    refine DirArithModel.le_sumUp f gg 0 g.K (fun k _ _ hk _ => ?_) h
    simp only [hgg, hk, ↓reduceIte, le_refl]
  have hsum0 : 0 ≤ ∑ k ∈ Finset.range g.K, gg (0 + k) :=
    Finset.sum_nonneg fun k hk => hgg0 _ (by simpa using Finset.mem_range.mp hk)
  have hinv := (Elem.hi_divNat (Elem.hi_cUp (α := α) 1 0) (by norm_num) g.K).mono
    (show (1 : ℝ) / g.K ≤ ((1 : ℤ) : ℝ) / 2 ^ 0 / g.K by norm_num)
  have hcol := Elem.hi_mul hgs hinv hsum0 (by positivity)
  have hrow := Elem.hi_add (Elem.hi_mul hw1 hth (mul_nonneg h2pk hsq0) (WP_T2.Theta_nonneg _))
    (Elem.hi_mul hw2 hcol (mul_nonneg (by positivity) hW2in) (by positivity))
  -- the real row bound
  have hreal := row_integral_le (θ := Theta (aJ kappa0 c0 x)) hκ0 hκ1 hc0 hx0 hxy hK gg
    (fun ρ hρ => WP_T2.antitone_Theta (by
      unfold aJ
      exact div_le_div_of_nonneg_right (by linarith [hρ.1]) hκ0.le)) hcell
  unfold J.rowHi
  refine hrow.mono (hreal.trans_eq ?_)
  simp only [zero_add]
  ring

/-- **Soundness of `rows`**: a passed check of the rows `i₀ ≤ i < i₁` bounds the part of (5.4)
over these rows by `b`. -/
theorem rows_sound {κ c : α} (hκ : vl κ = kappa0) (hc : vl c = c0) (g : JGrid) (i₀ i₁ : ℕ)
    (b : α) (h : J.rows κ c g i₀ i₁ b = true) :
    ∑ k ∈ Finset.range (i₁ - i₀), rowInt g.M (i₀ + k) ≤ vl b := by
  simp only [J.rows, J.rowsVal, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hM, hK⟩, hv⟩, hle⟩ := h
  have hs := DirArithModel.le_sumUp (J.rowHi κ c g) (rowInt g.M) i₀ (i₁ - i₀)
    (fun k _ _ hk _ => ((rowHi_sound hκ hc g hM hK k) hk).2) hv
  exact hs.2.trans (Elem.leC_spec hle).2.2

/-- The rows `i < cut K` grouped by the ranges `cut k ≤ i < cut (k + 1)`. -/
theorem sum_range_cut (f : ℕ → ℝ) {cut : ℕ → ℕ} (hmono : Monotone cut) (h0 : cut 0 = 0)
    (K : ℕ) : ∑ i ∈ Finset.range (cut K), f i =
      ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (cut (k + 1) - cut k), f (cut k + j) := by
  induction K with
  | zero => simp [h0]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih, ← Finset.sum_Ico_eq_sum_range,
      Finset.sum_range_add_sum_Ico _ (hmono (Nat.le_succ K))]

/-- The part `0 < ρ ≤ 6` of (5.4) is the sum of the `M` rows. -/
theorem setIntegral_Ioc_six_eq {M : ℕ} (hM : 0 < M) :
    ∫ ρ in Ioc (0 : ℝ) 6, 2 * Real.pi * ρ * Ew kappa0 c0 ρ =
      ∑ i ∈ Finset.range M, rowInt M i := by
  have hF := integrableOn_Ew kappa0_pos kappa0_lt_one c0_neg
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  set p : ℕ → ℝ := fun i => 6 * i / M with hp
  have hp0 : p 0 = 0 := by simp [p]
  have hpM : p M = 6 := by
    simp only [p]
    field_simp
  have hle : ∀ i, p i ≤ p (i + 1) := by
    intro i
    simp only [p]
    gcongr
    linarith
  have hint : ∀ i < M, IntervalIntegrable (fun ρ => 2 * Real.pi * ρ * Ew kappa0 c0 ρ) volume
      (p i) (p (i + 1)) := by
    intro i _
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le (hle i)).mpr (hF.mono_set ?_)
    intro ρ hρ
    exact lt_of_le_of_lt (by positivity) hρ.1
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hp0, hpM] at hsum
  rw [← intervalIntegral.integral_of_le (by norm_num), ← hsum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_of_le (hle i), rowInt]
  simp only [p]
  push_cast
  rfl

end WP_N4

open TSPCheck DirArithModel

/-- Proposition 5.3 with Lemma 5.2: checked row ranges that cover all rows bound `J`. -/
theorem J_def_le_of_rows {α : Type} [DirArith α] [DirArithModel α] {κ c : α}
    (hκ : val κ = kappa0) (hc : val c = c0) (g : JGrid) (K : ℕ) (cut : ℕ → ℕ) (b : ℕ → α)
    (hM : 0 < g.M) (h0 : cut 0 = 0) (hK : cut K = g.M) (hmono : Monotone cut)
    (hchk : ∀ k < K, TSPCheck.J.rows κ c g (cut k) (cut (k + 1)) (b k) = true) :
    J_def kappa0 c0 ≤ ∑ k ∈ Finset.range K, val (b k) + 1 / 10 ^ 20 := by
  have hF := integrableOn_Ew kappa0_pos kappa0_lt_one c0_neg
  have hsplit : J_def kappa0 c0 = (∫ ρ in Ioc (0 : ℝ) 6, 2 * Real.pi * ρ * Ew kappa0 c0 ρ) +
      ∫ ρ in Ioi (6 : ℝ), 2 * Real.pi * ρ * Ew kappa0 c0 ρ := by
    unfold J_def
    rw [← Ioc_union_Ioi_eq_Ioi (show (0 : ℝ) ≤ 6 by norm_num)]
    exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hF.mono_set Ioc_subset_Ioi_self) (hF.mono_set (Ioi_subset_Ioi (by norm_num)))
  have hgroup := WP_N4.sum_range_cut (WP_N4.rowInt g.M) hmono h0 K
  rw [hK] at hgroup
  rw [hsplit, WP_N4.setIntegral_Ioc_six_eq hM, hgroup]
  have h1 : ∑ k ∈ Finset.range K, ∑ j ∈ Finset.range (cut (k + 1) - cut k),
      WP_N4.rowInt g.M (cut k + j) ≤ ∑ k ∈ Finset.range K, val (b k) :=
    Finset.sum_le_sum fun k hk =>
      WP_N4.rows_sound hκ hc g _ _ _ (hchk k (Finset.mem_range.mp hk))
  linarith [WP_N4.tail_le]

end TSPConstant
