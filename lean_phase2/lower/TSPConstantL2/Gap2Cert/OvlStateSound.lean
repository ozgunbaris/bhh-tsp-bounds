/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.OvlPoisSound
import TSPConstantL2.Gap2Cert.OvlReal

/-!
# Soundness of the overlap checker, Poisson part: `c_state`

For the checker `cState` of `TSPCheckL2/Gap2/OvlPois.lean`, in every model `DirArithModel`:

* `ratLo1_spec`, `ratHi1_spec`, `gHiC_spec`: the bounds `g⁻ ≤ P(1, i)/π_i ≤ g⁺`;
* `mPat_spec`: the pattern value `m_i` is a lower bound of `mixMin g⁻ g⁺ D₀ D₁`;
* `cState_sound` (**Lemma O7 for one count state, checked form**): if the tables enclose the
  factors of the mean box `B`, the point `(A, a₂, a₃, U)` lies in `B`, `0 ≤ ν ≤ σ` and the
  pattern inputs enclose the weights `P(a, i)` of the memberships of `p₁`, then `cState` is a
  lower bound of `γ_cpl + γ_ovl` of `Overlap/Average.lean`;
* `cState_le_corrDens`: the same at a far point `x` of the corrected region, where
  `γ_cpl + γ_ovl ≤ corrDens x` (`corrDens_ge_gamma` of `OvlReal.lean`).

The pattern index `n < 4` of the checker is `i₂ + 2 i₃` (`patOf n = (i₂, i₃)`).
-/

open scoped NNReal

namespace TSPConstantL2

noncomputable section

namespace Gap2.Ovl

open TSPCheck TSPCheck.DirArith TSPCheck.Elem TSPConstant TSPConstant.Elem
open TSPConstantL2.Overlap
open TSPCheckL2.Gap2.Ovl
open BHHBounds (Pt)

variable {α : Type} [DirArith α] [DirArithModel α]

local notation "fin" => DirArith.isFin
local notation "vl" => DirArithModel.val

/-! ## Pattern indices -/

/-- The pattern `(i₂, i₃)` of the checker index `n = i₂ + 2 i₃`. -/
def patOf (n : ℕ) : Pat := (n == 1 || n == 3, n == 2 || n == 3)

/-- The checker index of a pattern. -/
def patIdx (i : Pat) : ℕ := (if i.1 then 1 else 0) + (if i.2 then 2 else 0)

theorem patOf_idx (i : Pat) : patOf (patIdx i) = i := by
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;> rfl

theorem patIdx_lt (i : Pat) : patIdx i < 4 := by
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;> decide

theorem sum_pat (F : ℕ → ℝ) : ∑ i : Pat, F (patIdx i) = ∑ n ∈ Finset.range 4, F n := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, patIdx, Finset.sum_range_succ,
    Finset.sum_range_zero]
  norm_num
  ring

theorem patI2_eq {n : ℕ} (hn : n < 4) : patI2 n = bitZ (patOf n).1 := by
  interval_cases n <;> rfl

theorem patI3_eq {n : ℕ} (hn : n < 4) : patI3 n = bitZ (patOf n).2 := by
  interval_cases n <;> rfl

/-! ## The bounds of `g` -/

/-- `ratLo1 a b` is a lower bound of `x / y` (`x ≥ 0`, `y > 0`). -/
theorem ratLo1_spec {a b : α × Bool} {x y : ℝ} (ha : Lo a x) (hb : Hi b y) (hx : 0 ≤ x)
    (hy : 0 < y) : Lo (ratLo1 a b) (x / y) := by
  have hr : Lo (lo0 (divLo a b)) (x / y) := lo_lo0 (lo_div ha hb hx hy) (div_nonneg hx hy.le)
  unfold ratLo1
  dsimp only
  split_ifs with hp hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨hc1, hc2⟩ := hc
    obtain ⟨f1, f2, hle⟩ := leC_spec hc2
    have h1 := DirArithModel.le_ofDyadicUp (α := α) 1 0 f1
    have h2 := (hr hc1).2
    intro hf
    refine ⟨hf, ?_⟩
    have h3 := (lo_one (α := α) hf).2
    norm_num at h1
    linarith
  · exact hr
  · exact lo_zLo (div_nonneg hx hy.le)

theorem hi_cap {r : α × Bool} {q : ℝ} (hr : Hi r q) (hq : q ≤ 1) :
    Hi (if r.2 && leC r.1 (ofDyadicDn 1 0) then r else cUp 1 0) q := by
  split_ifs
  · exact hr
  · exact hi_one.mono hq

/-- `ratHi1 a b` is an upper bound of `x / y` (`0 ≤ x ≤ y`, `y > 0`). -/
theorem ratHi1_spec {a b : α × Bool} {x y : ℝ} (ha : Hi a x) (hb : Lo b y) (hx : 0 ≤ x)
    (hy : 0 < y) (hxy : x ≤ y) : Hi (ratHi1 a b) (x / y) := by
  have hq : x / y ≤ 1 := (div_le_one hy).2 hxy
  have ha' : Hi (if a.2 && leC a.1 (ofDyadicDn 1 900) then withFlag a.2 (cUp 1 900) else a) x := by
    split_ifs with hc
    · simp only [Bool.and_eq_true] at hc
      obtain ⟨hc1, hc2⟩ := hc
      obtain ⟨f1, f2, hle⟩ := leC_spec hc2
      have h1 := DirArithModel.ofDyadicDn_le (α := α) 1 900 f2
      have h2 := (ha hc1).2
      exact hi_withFlag _ ((hi_cUp (α := α) 1 900).mono (h2.trans (hle.trans h1)))
    · exact ha
  unfold ratHi1
  exact hi_cap (hi_div ha' hb hx) hq

/-- `g⁺` of the checker is an upper bound of `x / y` (`0 ≤ x ≤ y`, `y > 0`). -/
theorem gHiC_spec {fui pl : α × Bool} {x y : ℝ} (hf : Hi fui x) (hp : Lo pl y) (hx : 0 ≤ x)
    (hxy : x ≤ y) (hy : 0 < y) : Hi (gHiC fui pl) (x / y) := by
  unfold gHiC
  split_ifs with h1 h2
  · simp only [Bool.and_eq_true] at h1
    have hv := (nonpos_spec h1.2).2
    have hxv := (hf h1.1).2
    have hx0 : x = 0 := le_antisymm (hxv.trans hv) hx
    rw [hx0, zero_div]
    exact hi_zHi le_rfl
  · exact ratHi1_spec hf hp hx hy hxy
  · exact hi_one.mono ((div_le_one hy).2 hxy)

theorem unitB_spec {g : α × Bool} (h : unitB g = true) :
    g.2 = true ∧ fin g.1 = true ∧ 0 ≤ vl g.1 ∧ vl g.1 ≤ 1 := by
  simp only [unitB, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨f1, f2, hle⟩ := leC_spec h3
  have h4 := DirArithModel.ofDyadicDn_le (α := α) 1 0 f2
  norm_num at h4
  exact ⟨h1, f1, (nonneg_spec h2).2, hle.trans h4⟩

/-! ## The pattern value `m_i` -/

theorem mixMin_nn {glo ghi D0 D1 : ℝ} (h0 : 0 ≤ glo) (h1 : glo ≤ 1) (h2 : 0 ≤ ghi) (h3 : ghi ≤ 1)
    (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) : 0 ≤ mixMin glo ghi D0 D1 := by
  unfold mixMin
  refine le_min ?_ ?_
  · exact add_nonneg (mul_nonneg (by linarith) hD0) (mul_nonneg h0 hD1)
  · exact add_nonneg (mul_nonneg (by linarith) hD0) (mul_nonneg h2 hD1)

theorem mixC_spec {g D0 D1 : α × Bool} {d0 d1 : ℝ} (hg : unitB g = true) (h0 : Lo D0 d0)
    (h1 : Lo D1 d1) (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    Lo (mixC g D0 D1) ((1 - vl g.1) * d0 + vl g.1 * d1) := by
  obtain ⟨gf, gfin, g0, g1⟩ := unitB_spec hg
  have hlo : Lo g (vl g.1) := fun _ => ⟨gfin, le_rfl⟩
  have hhi : Hi g (vl g.1) := fun _ => ⟨gfin, le_rfl⟩
  have hs : Lo (lo0 (subLo (cDn 1 0) g)) (1 - vl g.1) := lo_lo0 (lo_sub lo_one hhi) (by linarith)
  exact lo_addL (lo_mulL hs h0 (by linarith) hd0) (lo_mulL hlo h1 g0 hd1)
    (mul_nonneg (by linarith) hd0) (mul_nonneg g0 hd1)

/-- The real `g⁻` used by the pattern value: `val g⁻` if both ends are certified in `[0, 1]`. -/
def gLoR (gl gh : α × Bool) : ℝ := if unitB gl && unitB gh then vl gl.1 else 0

/-- The real `g⁺` used by the pattern value: `val g⁺` if both ends are certified in `[0, 1]`. -/
def gHiR (gl gh : α × Bool) : ℝ := if unitB gl && unitB gh then vl gh.1 else 1

theorem gLoR_mem (gl gh : α × Bool) : 0 ≤ gLoR gl gh ∧ gLoR gl gh ≤ 1 := by
  unfold gLoR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact ⟨(unitB_spec h.1).2.2.1, (unitB_spec h.1).2.2.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem gHiR_mem (gl gh : α × Bool) : 0 ≤ gHiR gl gh ∧ gHiR gl gh ≤ 1 := by
  unfold gHiR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact ⟨(unitB_spec h.2).2.2.1, (unitB_spec h.2).2.2.2⟩
  · exact ⟨zero_le_one, le_rfl⟩

/-- With `g⁻` a lower and `g⁺` an upper bound of `g ∈ [0, 1]`, the real ends enclose `g`. -/
theorem gR_encl {gl gh : α × Bool} {g : ℝ} (hl : Lo gl g) (hh : Hi gh g) (g0 : 0 ≤ g) (g1 : g ≤ 1) :
    gLoR gl gh ≤ g ∧ g ≤ gHiR gl gh := by
  unfold gLoR gHiR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact ⟨(hl (unitB_spec h.1).1).2, (hh (unitB_spec h.2).1).2⟩
  · exact ⟨g0, g1⟩

theorem mPat_spec {gl gh D0 D1 : α × Bool} {d0 d1 : ℝ} (h0 : Lo D0 d0) (h1 : Lo D1 d1)
    (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    Lo (mPat gl gh D0 D1) (mixMin (gLoR gl gh) (gHiR gl gh) d0 d1) := by
  have hnn := mixMin_nn (gLoR_mem gl gh).1 (gLoR_mem gl gh).2 (gHiR_mem gl gh).1
    (gHiR_mem gl gh).2 hd0 hd1
  unfold mPat
  split_ifs with h
  · have e1 : gLoR gl gh = vl gl.1 := by unfold gLoR; simp only [h, ↓reduceIte]
    have e2 : gHiR gl gh = vl gh.1 := by unfold gHiR; simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true] at h
    obtain ⟨-, -, a0, a1⟩ := unitB_spec h.1
    obtain ⟨-, -, b0, b1⟩ := unitB_spec h.2
    rw [e1, e2]
    unfold mixMin
    exact lo_minL (mixC_spec h.1 h0 h1 hd0 hd1) (mixC_spec h.2 h0 h1 hd0 hd1)
      (add_nonneg (mul_nonneg (by linarith) hd0) (mul_nonneg a0 hd1))
      (add_nonneg (mul_nonneg (by linarith) hd0) (mul_nonneg b0 hd1))
  · exact lo_zLo hnn

/-! ## The state of the pattern loop -/

section Loop

variable (k0 m2e m3e : ℤ) (fl fu πlo πhi : Pat4 α) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0)

/-- The pattern `n` is visited (`π⁺_n ≤ 0` is not certified). -/
def visB (n : ℕ) : Bool := !((πhi.get n).2 && nonpos (πhi.get n).1)

/-- The real `π⁻_n` of the loop: `val π⁻_n` if the pattern is visited and `π⁻_n ≥ 0` is certified,
else `0`. -/
def piR (n : ℕ) : ℝ :=
  if visB πhi n && ((πlo.get n).2 && nonneg (πlo.get n).1) then vl (πlo.get n).1 else 0

/-- The real ends of `g` of the pattern `n`. -/
def glR (n : ℕ) : ℝ := gLoR (ratLo1 (fl.get n) (πhi.get n)) (gHiC (fu.get n) (πlo.get n))

def ghR (n : ℕ) : ℝ := gHiR (ratLo1 (fl.get n) (πhi.get n)) (gHiC (fu.get n) (πlo.get n))

/-- `D_cov` without and with the point `x` of the pattern `n`. -/
def D0R (n : ℕ) : ℝ :=
  DcovLo (2 - k0 - bitZ false) (m2e - bitZ (patOf n).1) (m3e - bitZ (patOf n).2) B ν2 ν3 ν23 6

def D1R (n : ℕ) : ℝ :=
  DcovLo (2 - k0 - bitZ true) (m2e - bitZ (patOf n).1) (m3e - bitZ (patOf n).2) B ν2 ν3 ν23 6

/-- The real value bounded by `m_n`. -/
def MR (n : ℕ) : ℝ :=
  mixMin (glR fl fu πlo πhi n) (ghR fl fu πlo πhi n) (D0R k0 m2e m3e B ν2 ν3 ν23 n)
    (D1R k0 m2e m3e B ν2 ν3 ν23 n)

theorem MR_nn (n : ℕ) : 0 ≤ MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n :=
  mixMin_nn (gLoR_mem _ _).1 (gLoR_mem _ _).2 (gHiR_mem _ _).1 (gHiR_mem _ _).2
    (DcovLo_nonneg _ _ _ _ _ _ _ _) (DcovLo_nonneg _ _ _ _ _ _ _ _)

theorem piR_nn (n : ℕ) : 0 ≤ piR πlo πhi n := by
  unfold piR
  split_ifs with h
  · simp only [Bool.and_eq_true] at h
    exact (nonneg_spec h.2.2).2
  · exact le_rfl

/-- The invariant of the pattern loop after the patterns `n < j`. -/
def LoopInv (j : ℕ) (st : (α × Bool) × (α × Bool) × (α × Bool) × Bool) : Prop :=
  Hi st.1 (∑ n ∈ Finset.range j, piR πlo πhi n) ∧
    Lo st.2.1 (∑ n ∈ Finset.range j, piR πlo πhi n * MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n) ∧
    (∃ μ, Lo st.2.2.1 μ ∧ 0 ≤ μ ∧
      ∀ n < j, visB πhi n = true → μ ≤ MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n) ∧
    (st.2.2.2 = false → ∀ n < j, visB πhi n = false)

theorem loopInv_zero :
    LoopInv k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 0 ((zHi, zLo, zLo, false) :
      (α × Bool) × (α × Bool) × (α × Bool) × Bool) := by
  refine ⟨?_, ?_, ⟨0, lo_zLo le_rfl, le_rfl, fun n hn => absurd hn (Nat.not_lt_zero n)⟩,
    fun _ n hn => absurd hn (Nat.not_lt_zero n)⟩
  · simpa using hi_zHi (α := α) (x := 0) le_rfl
  · simpa using lo_zLo (α := α) (x := 0) le_rfl

end Loop

/-- **`m_n`**: the pattern value is a lower bound of `MR n`. -/
theorem cPatM_spec (k0 m2e m3e : ℤ) {B : MeanBox} {ν2 ν3 ν23 : ℝ≥0} {C : CovTabs α}
    (hC : CovSpec C B ν2 ν3 ν23) (fl fu πlo πhi : Pat4 α) (s2 s3 s23 : α) {n : ℕ} (hn : n < 4) :
    Lo (cPatM k0 m2e m3e fl fu πlo πhi s2 s3 s23 C n)
      (MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n) := by
  have h0 : Lo (dCov (2 - k0) (m2e - patI2 n) (m3e - patI3 n) s2 s3 s23 C)
      (D0R k0 m2e m3e B ν2 ν3 ν23 n) := by
    unfold D0R
    rw [← patI2_eq hn, ← patI3_eq hn, show (2 : ℤ) - k0 - bitZ false = 2 - k0 by simp [bitZ]]
    exact dCov_spec hC _ _ _ s2 s3 s23
  have h1 : Lo (if (fu.get n).2 && nonpos (fu.get n).1 then zLo
      else dCov (1 - k0) (m2e - patI2 n) (m3e - patI3 n) s2 s3 s23 C)
      (D1R k0 m2e m3e B ν2 ν3 ν23 n) := by
    split_ifs
    · exact lo_zLo (DcovLo_nonneg _ _ _ _ _ _ _ _)
    · unfold D1R
      rw [← patI2_eq hn, ← patI3_eq hn,
        show (2 : ℤ) - k0 - bitZ true = 1 - k0 by simp [bitZ]; ring]
      exact dCov_spec hC _ _ _ s2 s3 s23
  exact mPat_spec h0 h1 (DcovLo_nonneg _ _ _ _ _ _ _ _) (DcovLo_nonneg _ _ _ _ _ _ _ _)

/-- **One step of the pattern loop.** -/
theorem loopInv_step (k0 m2e m3e : ℤ) {B : MeanBox} {ν2 ν3 ν23 : ℝ≥0} {C : CovTabs α}
    (hC : CovSpec C B ν2 ν3 ν23) (fl fu πlo πhi : Pat4 α) (s2 s3 s23 : α) {j : ℕ} (hj : j < 4)
    {st : (α × Bool) × (α × Bool) × (α × Bool) × Bool}
    (h : LoopInv k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 j st) :
    LoopInv k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 (j + 1)
      (cStep k0 m2e m3e fl fu πlo πhi s2 s3 s23 C st j) := by
  obtain ⟨psum, acc, mmin, any⟩ := st
  obtain ⟨hps, hacc, ⟨μ, hμ, hμ0, hμle⟩, hany⟩ := h
  have hM := cPatM_spec k0 m2e m3e hC fl fu πlo πhi s2 s3 s23 hj
  have hM0 := MR_nn k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 j
  have hS0 : 0 ≤ ∑ n ∈ Finset.range j, piR πlo πhi n * MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n :=
    Finset.sum_nonneg fun n _ => mul_nonneg (piR_nn πlo πhi n) (MR_nn _ _ _ _ _ _ _ _ _ _ _ n)
  unfold cStep
  dsimp only
  by_cases hph : ((πhi.get j).2 && nonpos (πhi.get j).1) = true
  · -- skipped pattern: `piR j = 0`
    simp only [hph, ↓reduceIte]
    have hv : visB πhi j = false := by simp only [visB, hph, Bool.not_true]
    have hp0 : piR πlo πhi j = 0 := by simp only [piR, hv, Bool.false_and]; rfl
    unfold LoopInv
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hp0, add_zero, zero_mul, add_zero]
    refine ⟨hps, hacc, ⟨μ, hμ, hμ0, fun n hn hvn => ?_⟩, fun ha n hn => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | hn
      · exact hμle n hn hvn
      · subst hn; rw [hv] at hvn; exact absurd hvn Bool.false_ne_true
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | hn
      · exact hany ha n hn
      · subst hn; exact hv
  · have hv : visB πhi j = true := by
      simp only [visB, Bool.not_eq_true']
      simpa using hph
    simp only [hph, Bool.false_eq_true, ↓reduceIte]
    unfold LoopInv
    dsimp only
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    refine ⟨?_, ?_, ?_, fun ha => absurd ha (by decide)⟩
    · by_cases hpc : ((πlo.get j).2 && nonneg (πlo.get j).1) = true
      · have hp : piR πlo πhi j = vl (πlo.get j).1 := by
          unfold piR; rw [hv, hpc]; rfl
        simp only [hpc, ↓reduceIte]
        rw [hp]
        simp only [Bool.and_eq_true] at hpc
        exact hi_add hps fun _ => ⟨(nonneg_spec hpc.2).1, le_rfl⟩
      · have hp : piR πlo πhi j = 0 := by
          unfold piR; rw [hv, Bool.true_and]; simp only [hpc, Bool.false_eq_true, ↓reduceIte]
        simp only [hpc, Bool.false_eq_true, ↓reduceIte]
        rw [hp, add_zero]
        exact hps
    · by_cases hpc : ((πlo.get j).2 && nonneg (πlo.get j).1) = true
      · have hp : piR πlo πhi j = vl (πlo.get j).1 := by
          unfold piR; rw [hv, hpc]; rfl
        simp only [hpc, ↓reduceIte]
        rw [hp]
        simp only [Bool.and_eq_true] at hpc
        have hpl : Lo (πlo.get j) (vl (πlo.get j).1) := fun _ => ⟨(nonneg_spec hpc.2).1, le_rfl⟩
        exact lo_addL hacc (lo_mulL hpl hM (nonneg_spec hpc.2).2 hM0) hS0
          (mul_nonneg (nonneg_spec hpc.2).2 hM0)
      · have hp : piR πlo πhi j = 0 := by
          unfold piR; rw [hv, Bool.true_and]; simp only [hpc, Bool.false_eq_true, ↓reduceIte]
        simp only [hpc, Bool.false_eq_true, ↓reduceIte]
        rw [hp, zero_mul, add_zero]
        exact hacc
    · cases any
      · -- first visited pattern
        have hnone := hany rfl
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 j, hM, hM0, fun n hn hvn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | hn
        · rw [hnone n hn] at hvn; exact absurd hvn Bool.false_ne_true
        · subst hn; exact le_rfl
      · simp only [↓reduceIte]
        refine ⟨min μ (MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 j), lo_minL hμ hM hμ0 hM0,
          le_min hμ0 hM0, fun n hn hvn => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | hn
        · exact (min_le_left _ _).trans (hμle n hn hvn)
        · subst hn; exact min_le_right _ _

/-! ## The coupling part -/

theorem pmfBoxLo_spec {L H : α} {lo hi : ℝ≥0} (hL : fin L = true → vl L ≤ lo) (hlh : lo ≤ hi)
    (hH : fin H = true → (hi : ℝ) ≤ vl H) (k : ℤ) : Lo (pmfBoxLo L H k) (pLo lo hi k) :=
  (pTab_spec hL hlh hH).1 k

theorem cCpl_spec (k0 m2e m3e : ℤ) {M : MeanIv α} {B : MeanBox} (hM : MIv M B)
    {ta tb tU : PTab α} (hta : PSpec ta B.a2lo B.a2hi) (htb : PSpec tb B.a3lo B.a3hi)
    (htU : PSpec tU B.Ulo B.Uhi) {fl : Pat4 α} {f : Pat → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hfl : ∀ n < 4, Lo (fl.get n) (f (patOf n))) :
    Lo (cCpl k0 m2e m3e M fl ta tb tU)
      (pLo B.Alo B.Ahi (2 - k0) *
        (f (true, false) * v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
          f (false, true) * v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
          f (true, true) * (v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
            v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
            v11Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e))) := by
  obtain ⟨a10, a01, a11⟩ := vLo_spec hta htb htU m2e m3e
  have p10 := v10Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
  have p01 := v01Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
  have p11 := v11Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
  have f1 : Lo fl.v10 (f (true, false)) := hfl 1 (by norm_num)
  have f2 : Lo fl.v01 (f (false, true)) := hfl 2 (by norm_num)
  have f3 : Lo fl.v11 (f (true, true)) := hfl 3 (by norm_num)
  have q0 := hf0 (true, false)
  have q1 := hf0 (false, true)
  have q2 := hf0 (true, true)
  have hs := lo_addL (lo_addL (lo_mulL f1 a10 q0 p10) (lo_mulL f2 a01 q1 p01) (mul_nonneg q0 p10)
    (mul_nonneg q1 p01)) (lo_mulL f3 (lo_addL (lo_addL a10 a01 p10 p01) a11 (add_nonneg p10 p01)
      p11) q2 (add_nonneg (add_nonneg p10 p01) p11))
    (add_nonneg (mul_nonneg q0 p10) (mul_nonneg q1 p01))
    (mul_nonneg q2 (add_nonneg (add_nonneg p10 p01) p11))
  have hs0 : 0 ≤ f (true, false) * v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
      f (false, true) * v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
      f (true, true) * (v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
        v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
        v11Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e) := by positivity
  have hq := pmfBoxLo_spec (fun _ => hM.Alo) hM.A (fun _ => hM.Ahi) (2 - k0)
  unfold cCpl
  simp only []
  split_ifs
  · exact lo_mulL hq hs (pLo_nonneg _ _ _) hs0
  · exact lo_zLo (mul_nonneg (pLo_nonneg _ _ _) hs0)
  · exact lo_zLo (mul_nonneg (pLo_nonneg _ _ _) hs0)
  · exact lo_zLo (mul_nonneg (pLo_nonneg _ _ _) hs0)

/-! ## `c_state` -/

/-- **`c_state` (Lemma O7 for one count state, checked form).** -/
theorem cState_sound (k0 m2e m3e : ℤ) {M : MeanIv α} {B : MeanBox} (hM : MIv M B)
    {A a2 a3 U ν2 ν3 ν23 : ℝ≥0} (hB : B.Mem A a2 a3 U) (hA : ν2 + ν3 + ν23 ≤ A)
    (h2 : ν2 ≤ a2) (h3 : ν3 ≤ a3) (h23 : ν23 ≤ U) {C : CovTabs α} (hC : CovSpec C B ν2 ν3 ν23)
    {ta tb tU : PTab α} (hta : PSpec ta B.a2lo B.a2hi) (htb : PSpec tb B.a3lo B.a3hi)
    (htU : PSpec tU B.Ulo B.Uhi) (s2 s3 s23 : α) (P : Bool → Pat → ℝ) (hP : ∀ a i, 0 ≤ P a i)
    (hsum : ∑ i, (P false i + P true i) = 1) {fl fu πlo πhi : Pat4 α}
    (hfl : ∀ n < 4, Lo (fl.get n) (P true (patOf n)))
    (hfu : ∀ n < 4, Hi (fu.get n) (P true (patOf n)))
    (hπlo : ∀ n < 4, Lo (πlo.get n) (P false (patOf n) + P true (patOf n)))
    (hπhi : ∀ n < 4, Hi (πhi.get n) (P false (patOf n) + P true (patOf n))) :
    Lo (cState k0 m2e m3e M fl fu πlo πhi s2 s3 s23 C ta tb tU)
      (gammaCpl k0 m2e m3e A a2 a3 U (P true) + gammaOvl k0 m2e m3e A a2 a3 U ν2 ν3 ν23 P) := by
  -- the loop
  have hL := loopInv_step k0 m2e m3e hC fl fu πlo πhi s2 s3 s23 (by norm_num : 3 < 4)
    (loopInv_step k0 m2e m3e hC fl fu πlo πhi s2 s3 s23 (by norm_num : 2 < 4)
      (loopInv_step k0 m2e m3e hC fl fu πlo πhi s2 s3 s23 (by norm_num : 1 < 4)
        (loopInv_step k0 m2e m3e hC fl fu πlo πhi s2 s3 s23 (by norm_num : 0 < 4)
          (loopInv_zero k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23))))
  set r := [0, 1, 2, 3].foldl (cStep k0 m2e m3e fl fu πlo πhi s2 s3 s23 C)
    ((zHi, zLo, zLo, false) : (α × Bool) × (α × Bool) × (α × Bool) × Bool) with hr
  have hr' : r = cStep k0 m2e m3e fl fu πlo πhi s2 s3 s23 C (cStep k0 m2e m3e fl fu πlo πhi s2 s3
      s23 C (cStep k0 m2e m3e fl fu πlo πhi s2 s3 s23 C (cStep k0 m2e m3e fl fu πlo πhi s2 s3 s23
        C (zHi, zLo, zLo, false) 0) 1) 2) 3 := rfl
  rw [← hr'] at hL
  obtain ⟨hps, hacc, ⟨μ, hμ, hμ0, hμle⟩, -⟩ := hL
  -- the real weights
  set π : Pat → ℝ := fun i => P false i + P true i with hπdef
  have hπn : ∀ n < 4, piR πlo πhi n ≤ π (patOf n) := by
    intro n hn
    unfold piR
    split_ifs with h
    · simp only [Bool.and_eq_true] at h
      exact (hπlo n hn h.2.1).2
    · exact add_nonneg (hP _ _) (hP _ _)
  have hpsum : ∑ n ∈ Finset.range 4, piR πlo πhi n ≤ 1 := by
    have e : ∑ n ∈ Finset.range 4, π (patOf n) = 1 := by
      rw [← sum_pat (fun n => π (patOf n))]
      simp only [patOf_idx]
      exact hsum
    rw [← e]
    exact Finset.sum_le_sum fun n hn => hπn n (Finset.mem_range.1 hn)
  -- the real form of the checker value
  have hcpl0 : 0 ≤ P true (true, false) * v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
      P true (false, true) * v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
      P true (true, true) * (v10Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
        v01Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e +
        v11Lo B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e) := by
    have p10 := v10Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
    have p01 := v01Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
    have p11 := v11Lo_nonneg B.a2lo B.a2hi B.a3lo B.a3hi B.Ulo B.Uhi m2e m3e
    have q1 := hP true (true, false)
    have q2 := hP true (false, true)
    have q3 := hP true (true, true)
    positivity
  have hval := lo_addL (lo_addL (cCpl_spec k0 m2e m3e hM hta htb htU (fun i => hP true i) hfl) hacc
    (mul_nonneg (pLo_nonneg _ _ _) hcpl0)
    (Finset.sum_nonneg fun n _ => mul_nonneg (piR_nn πlo πhi n) (MR_nn _ _ _ _ _ _ _ _ _ _ _ n)))
    (lo_mulL (lo_lo0 (lo_sub lo_one hps) (by linarith)) hμ (by linarith) hμ0)
    (add_nonneg (mul_nonneg (pLo_nonneg _ _ _) hcpl0)
    (Finset.sum_nonneg fun n _ => mul_nonneg (piR_nn πlo πhi n) (MR_nn _ _ _ _ _ _ _ _ _ _ _ n)))
    (mul_nonneg (by linarith) hμ0)
  -- the real bound of Lemma O7
  have hle := gammaLo_le k0 m2e m3e hB hA h2 h3 h23 6 P hP hsum (fl := P true)
    (πlo := fun i => piR πlo πhi (patIdx i)) (glo := fun i => glR fl fu πlo πhi (patIdx i))
    (ghi := fun i => ghR fl fu πlo πhi (patIdx i)) (mmin := μ) (fun i => hP true i)
    (fun i => le_rfl) (fun i => piR_nn πlo πhi _)
    (fun i => by simpa [patOf_idx] using hπn (patIdx i) (patIdx_lt i))
    (fun i hi => ?_) (fun i hi => ?_)
  · refine hval.mono (le_of_eq_of_le ?_ hle)
    unfold gammaLo
    have e1 : ∑ i : Pat, piR πlo πhi (patIdx i) = ∑ n ∈ Finset.range 4, piR πlo πhi n :=
      sum_pat _
    have e2 : ∑ i : Pat, piR πlo πhi (patIdx i) * mixMin (glR fl fu πlo πhi (patIdx i))
        (ghR fl fu πlo πhi (patIdx i))
        (DcovLo (2 - k0 - bitZ false) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 6)
        (DcovLo (2 - k0 - bitZ true) (m2e - bitZ i.1) (m3e - bitZ i.2) B ν2 ν3 ν23 6) =
        ∑ n ∈ Finset.range 4, piR πlo πhi n * MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n := by
      rw [← sum_pat (fun n => piR πlo πhi n * MR k0 m2e m3e fl fu πlo πhi B ν2 ν3 ν23 n)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [MR, D0R, D1R, patOf_idx]
    rw [e1, e2]
    ring
  · -- the ends of `g`
    have hn := patIdx_lt i
    have e : patOf (patIdx i) = i := patOf_idx i
    have hl := ratLo1_spec (hfl _ hn) (hπhi _ hn) (hP _ _) (by rw [e]; exact hi)
    have hh := gHiC_spec (hfu _ hn) (hπlo _ hn) (hP _ _) (le_add_of_nonneg_left (hP _ _))
      (by rw [e]; exact hi)
    rw [e] at hl hh
    have g0 : 0 ≤ P true i / (P false i + P true i) := div_nonneg (hP _ _) hi.le
    have g1 : P true i / (P false i + P true i) ≤ 1 :=
      (div_le_one hi).2 (le_add_of_nonneg_left (hP _ _))
    exact gR_encl hl hh g0 g1
  · -- `μ ≤ m_i` for every pattern of positive weight
    have hn := patIdx_lt i
    have hv : visB πhi (patIdx i) = true := by
      cases hvb : visB πhi (patIdx i) with
      | true => rfl
      | false =>
        exfalso
        have hc : ((πhi.get (patIdx i)).2 && nonpos (πhi.get (patIdx i)).1) = true := by
          simpa [visB] using hvb
        simp only [Bool.and_eq_true] at hc
        have h1 := (hπhi _ hn hc.1).2
        have h2 := (nonpos_spec hc.2).2
        rw [patOf_idx] at h1
        linarith
    have := hμle _ hn hv
    simpa only [MR, D0R, D1R, patOf_idx] using this

/-- **`c_state` at a far point**: under the hypotheses of `corrDens_ge_gamma`, with the box `B` of
the means `(A_x, a₂, a₃, U)` and pattern inputs that enclose the weights `wP`, `cState` is a lower
bound of the correction density `corrDens x`. -/
theorem cState_le_corrDens {κ c t : ℝ} {p2 p3 x : Pt} (hr2 : 0 < nrm p2) (hx : nrm p3 < nrm x)
    (hR2 : x ∉ regR κ p2) (hR3 : x ∉ regR κ p3) {M : MeanIv α} {B : MeanBox} (hM : MIv M B)
    (hB : B.Mem (mAx κ c t p3 x) (mA2 κ c t p2 p3) (mA3 κ c t p2 p3) (mU κ c t p2 p3))
    {ν2 ν3 ν23 : ℝ≥0} (hν2 : ν2 ≤ sig κ c t p2 p3 x {0, 1}) (hν3 : ν3 ≤ sig κ c t p2 p3 x {0, 2})
    (hν23 : ν23 ≤ sig κ c t p2 p3 x {0, 1, 2}) {C : CovTabs α} (hC : CovSpec C B ν2 ν3 ν23)
    {ta tb tU : PTab α} (hta : PSpec ta B.a2lo B.a2hi) (htb : PSpec tb B.a3lo B.a3hi)
    (htU : PSpec tU B.Ulo B.Uhi) (s2 s3 s23 : α) {fl fu πlo πhi : Pat4 α}
    (hfl : ∀ n < 4, Lo (fl.get n) (wP κ c t p2 p3 x true (patOf n)))
    (hfu : ∀ n < 4, Hi (fu.get n) (wP κ c t p2 p3 x true (patOf n)))
    (hπlo : ∀ n < 4, Lo (πlo.get n)
      (wP κ c t p2 p3 x false (patOf n) + wP κ c t p2 p3 x true (patOf n)))
    (hπhi : ∀ n < 4, Hi (πhi.get n)
      (wP κ c t p2 p3 x false (patOf n) + wP κ c t p2 p3 x true (patOf n))) :
    Lo (cState (k0Z κ c t p2 p3 x) (m2eZ κ c t p2 p3 x) (m3eZ κ c t p2 p3 x) M fl fu πlo πhi
      s2 s3 s23 C ta tb tU) (corrDens κ c t p2 p3 x) := by
  obtain ⟨hA, h2, h3, h23⟩ := atom_facts κ c t p2 p3 x
  have hsum : ∑ i, (wP κ c t p2 p3 x false i + wP κ c t p2 p3 x true i) = 1 := by
    have h := sum_Pw hr2 (measurableSet_gdisk κ c t (nrm p3) x)
      (measurableSet_gdisk κ c t (nrm p3) p2) (measurableSet_gdisk κ c t (nrm p3) p3)
    rw [Fintype.sum_bool, ← Finset.sum_add_distrib] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold wP
    ring
  have hAν : ν2 + ν3 + ν23 ≤ mAx κ c t p3 x :=
    le_trans (add_le_add (add_le_add hν2 hν3) hν23) hA
  exact (cState_sound _ _ _ hM hB hAν (hν2.trans h2) (hν3.trans h3) (hν23.trans h23) hC hta htb
    htU s2 s3 s23 (wP κ c t p2 p3 x) (fun a i => Pw_nonneg _ _ _ _ a i) hsum hfl hfu hπlo hπhi).mono
    (corrDens_ge_gamma hx hR2 hR3 hν2 hν3 hν23)

end Gap2.Ovl

end

end TSPConstantL2
