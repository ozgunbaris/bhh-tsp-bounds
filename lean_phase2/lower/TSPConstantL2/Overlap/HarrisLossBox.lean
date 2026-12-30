/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.HarrisLoss
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Corollary O3: the Harris loss over a box of means (interval form)

Statement O3 of `lean_lower2/PLAN.md` Section 3.3, second part (Corollary O3 of
`gap2/overlap/DESIGN_OVERLAP.md`, Section 4.6 of the proof note). The private means `A, a₂, a₃, U`
range over a box `MeanBox`, the shared means `ν` are exact numbers. Every factor of the terms of
Lemma O3 is replaced by its minimum over its mean interval:
* `p_μ(n)` by the smaller of its values at the two ends (`pmass_min_le`: `μ ↦ e^{-μ} μ^n` is
  log-concave, so it is unimodal);
* `P(Po(μ) ≥ m)` by its value at the lower end (`sf_mono_mean`);
* a range probability by the sum of the minima of its masses (`prangeLo_le`);
* `v₁₀, v₀₁, v₁₁` by sums of products of the minima of their one-mean factors (`v10Lo_le`,
  `v01Lo_le`, `v11Lo_le`; the rule of `vp_poisson._tri_sum`),
and only the terms with `w' ≤ W_T` and shared counts `j ≤ K` are kept. `DcovLo` mirrors
`ovl_verified.D_cov` (without its rounding), and `harris_loss_box` proves
`DcovLo ≤ Φ(0) - Φ(ν)` at every point of the box.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-! ### Minima of the one-mean factors -/

theorem pmass_eq_exp (n : ℕ) {x : ℝ≥0} (hx : 0 < x) :
    pmass x n = Real.exp ((n : ℝ) * Real.log x - x) / (n.factorial : ℝ) := by
  unfold pmass
  have hx' : (0 : ℝ) < x := hx
  rw [sub_eq_add_neg, Real.exp_add, ← Real.log_pow, Real.exp_log (pow_pos hx' n)]
  ring

/-- **Unimodality**: on `[lo, hi]` the Poisson mass `p_μ(n)` is at least the smaller of its values
at the two ends. -/
theorem pmass_min_le {lo hi μ : ℝ≥0} (hlo : lo ≤ μ) (hhi : μ ≤ hi) (n : ℕ) :
    min (pmass lo n) (pmass hi n) ≤ pmass μ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine (min_le_right _ _).trans ?_
    simp only [pmass, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
    exact Real.exp_le_exp.2 (neg_le_neg (NNReal.coe_le_coe.2 hhi))
  rcases eq_or_ne lo 0 with hl | hl
  · refine (min_le_left _ _).trans ?_
    rw [hl]
    simp only [pmass, NNReal.coe_zero, zero_pow hn.ne', mul_zero, zero_div]
    exact pmass_nonneg μ n
  · replace hl : 0 < lo := pos_iff_ne_zero.2 hl
    have hμ : 0 < μ := lt_of_lt_of_le hl hlo
    have hh : 0 < hi := lt_of_lt_of_le hμ hhi
    set g : ℝ → ℝ := fun x => (n : ℝ) * Real.log x - x with hg
    have hconc : ConcaveOn ℝ (Ioi 0) g := by
      have h1 : ConcaveOn ℝ (Ioi (0 : ℝ)) fun x : ℝ => (n : ℝ) • Real.log x :=
        strictConcaveOn_log_Ioi.concaveOn.smul (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
      have h2 : ConcaveOn ℝ (Ioi (0 : ℝ)) fun x : ℝ => -id x :=
        (convexOn_id (𝕜 := ℝ) (convex_Ioi (0 : ℝ))).neg
      have h3 := h1.add h2
      refine h3.congr fun x _ => ?_
      simp [hg, smul_eq_mul, sub_eq_add_neg]
    have hseg : (μ : ℝ) ∈ segment ℝ (lo : ℝ) (hi : ℝ) := by
      rw [segment_eq_Icc (NNReal.coe_le_coe.2 (hlo.trans hhi))]
      exact ⟨NNReal.coe_le_coe.2 hlo, NNReal.coe_le_coe.2 hhi⟩
    have key := hconc.ge_on_segment (show (lo : ℝ) ∈ Ioi 0 from hl)
      (show (hi : ℝ) ∈ Ioi 0 from hh) hseg
    rw [pmass_eq_exp n hl, pmass_eq_exp n hh, pmass_eq_exp n hμ]
    have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
    rcases le_total (g lo) (g hi) with h | h
    · rw [min_eq_left h] at key
      refine (min_le_left _ _).trans ?_
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 key) hf.le
    · rw [min_eq_right h] at key
      refine (min_le_right _ _).trans ?_
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 key) hf.le

/-- The minimum of `p_μ(k)` over `[lo, hi]` (`0` for `k < 0`). -/
def pLo (lo hi : ℝ≥0) (k : ℤ) : ℝ := min (pmassZ lo k) (pmassZ hi k)

theorem pLo_nonneg (lo hi : ℝ≥0) (k : ℤ) : 0 ≤ pLo lo hi k :=
  le_min (pmassZ_nonneg lo k) (pmassZ_nonneg hi k)

theorem pLo_le {lo hi μ : ℝ≥0} (hlo : lo ≤ μ) (hhi : μ ≤ hi) (k : ℤ) :
    pLo lo hi k ≤ pmassZ μ k := by
  unfold pLo pmassZ
  split_ifs with hk
  · exact pmass_min_le hlo hhi _
  · simp

theorem pmassZ_natCast (μ : ℝ≥0) (n : ℕ) : pmassZ μ (n : ℤ) = pmass μ n := by
  simp [pmassZ]

/-- The lower bound of a range probability: the sum of the minima of its masses. -/
def prangeLo (lo hi : ℝ≥0) (l h : ℤ) : ℝ :=
  ∑ i ∈ Finset.range (h + 1 - l).toNat, pLo lo hi (l + i)

theorem prangeLo_nonneg (lo hi : ℝ≥0) (l h : ℤ) : 0 ≤ prangeLo lo hi l h :=
  Finset.sum_nonneg fun _ _ => pLo_nonneg lo hi _

theorem prangeLo_le {lo hi μ : ℝ≥0} (hlo : lo ≤ μ) (hhi : μ ≤ hi) (l h : ℤ) :
    prangeLo lo hi l h ≤ rangeP μ l h :=
  Finset.sum_le_sum fun _ _ => pLo_le hlo hhi _

/-! ### The pivotal masses as finite sums of products of one-mean factors -/

theorem v10_eq_sum (a b s : ℝ≥0) (m2 m3 : ℤ) :
    v10 a b s m2 m3 = ∑ y ∈ Finset.range m2.toNat,
      pmass s y * pmassZ a (m2 - 1 - y) * sf b (m3 - y) := by
  rw [v10_eq_int, integral_po, tsum_eq_sum (s := Finset.range m2.toNat)]
  · exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  · intro y hy
    rw [Finset.mem_range, not_lt] at hy
    rw [pmassZ_eq_zero_of_neg a (by omega)]
    ring

theorem v01_eq_sum (a b s : ℝ≥0) (m2 m3 : ℤ) :
    v01 a b s m2 m3 = ∑ y ∈ Finset.range m3.toNat,
      pmass s y * sf a (m2 - y) * pmassZ b (m3 - 1 - y) := by
  rw [v01_eq_int, integral_po, tsum_eq_sum (s := Finset.range m3.toNat)]
  · exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  · intro y hy
    rw [Finset.mem_range, not_lt] at hy
    rw [pmassZ_eq_zero_of_neg b (by omega)]
    ring

theorem v11_eq_sum (a b s : ℝ≥0) (m2 m3 : ℤ) :
    v11 a b s m2 m3 = ∑ y ∈ Finset.range (min m2 m3).toNat,
      pmass s y * pmassZ a (m2 - 1 - y) * pmassZ b (m3 - 1 - y) := by
  rw [v11, integral_po, tsum_eq_sum (s := Finset.range (min m2 m3).toNat)]
  · exact Finset.sum_congr rfl fun y _ => (mul_assoc _ _ _).symm
  · intro y hy
    rw [Finset.mem_range, not_lt] at hy
    rcases le_total m2 m3 with h | h
    · rw [min_eq_left h] at hy
      rw [pmassZ_eq_zero_of_neg a (by omega)]; ring
    · rw [min_eq_right h] at hy
      rw [pmassZ_eq_zero_of_neg b (by omega)]; ring

/-- Lower bound of `v₁₀` over `a ∈ [alo, ahi]`, `b ∈ [blo, bhi]`, `s ∈ [slo, shi]`. -/
def v10Lo (alo ahi blo bhi slo shi : ℝ≥0) (m2 m3 : ℤ) : ℝ :=
  ∑ y ∈ Finset.range m2.toNat, pLo slo shi y * pLo alo ahi (m2 - 1 - y) * sf blo (m3 - y)

/-- Lower bound of `v₀₁` over the box of means. -/
def v01Lo (alo ahi blo bhi slo shi : ℝ≥0) (m2 m3 : ℤ) : ℝ :=
  ∑ y ∈ Finset.range m3.toNat, pLo slo shi y * sf alo (m2 - y) * pLo blo bhi (m3 - 1 - y)

/-- Lower bound of `v₁₁` over the box of means. -/
def v11Lo (alo ahi blo bhi slo shi : ℝ≥0) (m2 m3 : ℤ) : ℝ :=
  ∑ y ∈ Finset.range (min m2 m3).toNat,
    pLo slo shi y * pLo alo ahi (m2 - 1 - y) * pLo blo bhi (m3 - 1 - y)

theorem mul3_le {x1 x2 x3 y1 y2 y3 : ℝ} (h1 : x1 ≤ y1) (h2 : x2 ≤ y2) (h3 : x3 ≤ y3)
    (p1 : 0 ≤ x1) (p2 : 0 ≤ x2) (p3 : 0 ≤ x3) : x1 * x2 * x3 ≤ y1 * y2 * y3 :=
  mul_le_mul (mul_le_mul h1 h2 p2 (p1.trans h1)) h3 p3 (mul_nonneg (p1.trans h1) (p2.trans h2))

theorem v10Lo_nonneg (alo ahi blo bhi slo shi : ℝ≥0) (m2 m3 : ℤ) :
    0 ≤ v10Lo alo ahi blo bhi slo shi m2 m3 :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pLo_nonneg _ _ _) (pLo_nonneg _ _ _)) (sf_nonneg _ _)

theorem v01Lo_nonneg (alo ahi blo bhi slo shi : ℝ≥0) (m2 m3 : ℤ) :
    0 ≤ v01Lo alo ahi blo bhi slo shi m2 m3 :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pLo_nonneg _ _ _) (sf_nonneg _ _)) (pLo_nonneg _ _ _)

theorem v11Lo_nonneg (alo ahi blo bhi slo shi : ℝ≥0) (m2 m3 : ℤ) :
    0 ≤ v11Lo alo ahi blo bhi slo shi m2 m3 :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (pLo_nonneg _ _ _) (pLo_nonneg _ _ _)) (pLo_nonneg _ _ _)

theorem v10Lo_le {alo ahi blo bhi slo shi a b s : ℝ≥0} (ha : alo ≤ a) (ha' : a ≤ ahi)
    (hb : blo ≤ b) (hs : slo ≤ s) (hs' : s ≤ shi) (m2 m3 : ℤ) :
    v10Lo alo ahi blo bhi slo shi m2 m3 ≤ v10 a b s m2 m3 := by
  rw [v10_eq_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← pmassZ_natCast]
  exact mul3_le (pLo_le hs hs' _) (pLo_le ha ha' _) (sf_mono_mean hb _) (pLo_nonneg _ _ _)
    (pLo_nonneg _ _ _) (sf_nonneg _ _)

theorem v01Lo_le {alo ahi blo bhi slo shi a b s : ℝ≥0} (ha : alo ≤ a) (hb : blo ≤ b)
    (hb' : b ≤ bhi) (hs : slo ≤ s) (hs' : s ≤ shi) (m2 m3 : ℤ) :
    v01Lo alo ahi blo bhi slo shi m2 m3 ≤ v01 a b s m2 m3 := by
  rw [v01_eq_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← pmassZ_natCast]
  exact mul3_le (pLo_le hs hs' _) (sf_mono_mean ha _) (pLo_le hb hb' _) (pLo_nonneg _ _ _)
    (sf_nonneg _ _) (pLo_nonneg _ _ _)

theorem v11Lo_le {alo ahi blo bhi slo shi a b s : ℝ≥0} (ha : alo ≤ a) (ha' : a ≤ ahi)
    (hb : blo ≤ b) (hb' : b ≤ bhi) (hs : slo ≤ s) (hs' : s ≤ shi) (m2 m3 : ℤ) :
    v11Lo alo ahi blo bhi slo shi m2 m3 ≤ v11 a b s m2 m3 := by
  rw [v11_eq_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← pmassZ_natCast]
  exact mul3_le (pLo_le hs hs' _) (pLo_le ha ha' _) (pLo_le hb hb' _) (pLo_nonneg _ _ _)
    (pLo_nonneg _ _ _) (pLo_nonneg _ _ _)

/-! ### Lower bounds of the remainder from lower bounds of its two factors -/

/-- If `0 ≤ r(w, w') ≤ φ(w) - φ(w')` and `0 ≤ v(w, w') ≤ ψ(w') - ψ(w)` for `w < w'`, the finite
sum over `w < w' < N` of `p(w) p(w') r v` is at most the remainder of Lemma O1. -/
theorem chebRem_ge {ε : ℝ≥0} {φ ψ : ℕ → ℝ} {C D : ℝ} (hφ : ∀ n, |φ n| ≤ C)
    (hψ : ∀ n, |ψ n| ≤ D) (hφa : Antitone φ) (hψm : Monotone ψ) (r v : ℕ → ℕ → ℝ)
    (hr0 : ∀ w w', w < w' → 0 ≤ r w w') (hr : ∀ w w', w < w' → r w w' ≤ φ w - φ w')
    (hv0 : ∀ w w', w < w' → 0 ≤ v w w') (hv : ∀ w w', w < w' → v w w' ≤ ψ w' - ψ w) (N : ℕ) :
    ∑ w' ∈ Finset.range N, ∑ w ∈ Finset.range w', pmass ε w * pmass ε w' * (r w w' * v w w') ≤
      chebRem ε φ ψ := by
  refine le_trans ?_ (sum_chebTerm_le ε hφ hψ hφa hψm (Finset.range N))
  refine Finset.sum_le_sum fun w' _ => Finset.sum_le_sum fun w hw => ?_
  have hlt := Finset.mem_range.1 hw
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hr w w' hlt) (hv w w' hlt) (hv0 w w' hlt) (sub_nonneg.2 (hφa hlt.le)))
    (mul_nonneg (pmass_nonneg ε w) (pmass_nonneg ε w'))

/-- A finite part of `∫ f dPo(μ) = ∑ p_μ(j) f(j)` with `f ≥ 0` bounded. -/
theorem sum_le_integral_po (μ : ℝ≥0) {f : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |f n| ≤ C)
    (h0 : ∀ n, 0 ≤ f n) (s : Finset ℕ) :
    ∑ j ∈ s, pmass μ j * f j ≤ ∫ j, f j ∂poissonMeasure μ := by
  rw [integral_po]
  exact (summable_pmass_mul μ hf).sum_le_tsum s fun j _ => mul_nonneg (pmass_nonneg μ j) (h0 j)

/-! ### The box of private means and the lower bound `DcovLo` -/

/-- A box of the private areas `A ∈ [Alo, Ahi]`, `a₂ ∈ [a2lo, a2hi]`, `a₃ ∈ [a3lo, a3hi]`,
`U ∈ [Ulo, Uhi]`. -/
structure MeanBox where
  Alo : ℝ≥0
  Ahi : ℝ≥0
  a2lo : ℝ≥0
  a2hi : ℝ≥0
  a3lo : ℝ≥0
  a3hi : ℝ≥0
  Ulo : ℝ≥0
  Uhi : ℝ≥0

/-- `(A, a₂, a₃, U)` lies in the box. -/
def MeanBox.Mem (B : MeanBox) (A a2 a3 U : ℝ≥0) : Prop :=
  B.Alo ≤ A ∧ A ≤ B.Ahi ∧ B.a2lo ≤ a2 ∧ a2 ≤ B.a2hi ∧ B.a3lo ≤ a3 ∧ a3 ≤ B.a3hi ∧
    B.Ulo ≤ U ∧ U ≤ B.Uhi

/-- Inner lower bound of one step: `∑_{w < w' ≤ W_T} p p' rLo vLo`. -/
def stepLo (ε : ℝ≥0) (r v : ℕ → ℕ → ℝ) (WT : ℕ) : ℝ :=
  ∑ w' ∈ Finset.range (WT + 1), ∑ w ∈ Finset.range w', pmass ε w * pmass ε w' * (r w w' * v w w')

/-- Lower bound of `T₁` over the box (step 1 of `D_cov`). -/
def T1Lo (K m2 m3 : ℤ) (B : MeanBox) (ν2 : ℝ≥0) (WT : ℕ) : ℝ :=
  stepLo ν2 (fun w w' => prangeLo (B.Alo - ν2) (B.Ahi - ν2) (K - w' + 1) (K - w))
    (fun w w' => ∑ y ∈ Finset.Ico w w',
      v10Lo (B.a2lo - ν2) (B.a2hi - ν2) B.a3lo B.a3hi B.Ulo B.Uhi (m2 - y) m3) WT

/-- Lower bound of `T₂` over the box (step 2 of `D_cov`). -/
def T2Lo (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 : ℝ≥0) (WT : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (K.toNat + 1), pmass ν2 j *
    stepLo ν3 (fun w w' => prangeLo (B.Alo - ν2 - ν3) (B.Ahi - ν2 - ν3) (K - j - w' + 1) (K - j - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w',
        v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) B.Ulo B.Uhi (m2 - j)
          (m3 - y)) WT

/-- Lower bound of `T₃` over the box (step 3 of `D_cov`). -/
def T3Lo (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) (WT : ℕ) : ℝ :=
  ∑ j2 ∈ Finset.range (K.toNat + 1), ∑ j3 ∈ Finset.range (K.toNat + 1),
    pmass ν2 j2 * pmass ν3 j3 *
    stepLo ν23 (fun w w' => prangeLo (B.Alo - ν2 - ν3 - ν23) (B.Ahi - ν2 - ν3 - ν23)
        (K - j2 - j3 - w' + 1) (K - j2 - j3 - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w',
        (v10Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23) (B.Uhi - ν23)
            (m2 - j2 - y) (m3 - j3 - y) +
          v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
            (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
          v11Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
            (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y))) WT

/-- `D_cov` of `ovl_verified.py` in exact arithmetic: the lower bound of `Φ(0) - Φ(ν)` over the box
by Corollary O3. -/
def DcovLo (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) (WT : ℕ) : ℝ :=
  T1Lo K m2 m3 B ν2 WT + T2Lo K m2 m3 B ν2 ν3 WT + T3Lo K m2 m3 B ν2 ν3 ν23 WT

theorem T1Lo_le (K m2 m3 : ℤ) {B : MeanBox} {A a2 a3 U : ℝ≥0} (hB : B.Mem A a2 a3 U)
    (ν2 : ℝ≥0) (WT : ℕ) : T1Lo K m2 m3 B ν2 WT ≤ T1 K m2 m3 A a2 a3 U ν2 := by
  obtain ⟨hA1, hA2, h21, h22, h31, h32, hU1, hU2⟩ := hB
  refine chebRem_ge (abs_phi2_le K _ 0 0 0) (abs_psi2_le m2 m3 _ _ _ 0 0 0)
    (phi2_anti K _ 0 0 0) (psi2_mono m2 m3 _ _ _ 0 0 0) _ _
    (fun w w' _ => prangeLo_nonneg _ _ _ _) (fun w w' hlt => ?_)
    (fun w w' _ => Finset.sum_nonneg fun _ _ => v10Lo_nonneg _ _ _ _ _ _ _ _)
    (fun w w' hlt => ?_) (WT + 1)
  · rw [phi2_sub K _ 0 0 0 hlt.le]
    simp only [Nat.cast_zero, sub_zero]
    exact prangeLo_le (tsub_le_tsub_right hA1 ν2) (tsub_le_tsub_right hA2 ν2) _ _
  · rw [psi2_sub m2 m3 _ _ _ 0 0 0 hlt.le]
    simp only [Nat.cast_zero, sub_zero]
    exact Finset.sum_le_sum fun y _ => v10Lo_le (tsub_le_tsub_right h21 ν2)
      (tsub_le_tsub_right h22 ν2) h31 hU1 hU2 _ _

theorem T2Lo_le (K m2 m3 : ℤ) {B : MeanBox} {A a2 a3 U : ℝ≥0} (hB : B.Mem A a2 a3 U)
    (ν2 ν3 : ℝ≥0) (WT : ℕ) : T2Lo K m2 m3 B ν2 ν3 WT ≤ T2 K m2 m3 A a2 a3 U ν2 ν3 := by
  obtain ⟨hA1, hA2, h21, h22, h31, h32, hU1, hU2⟩ := hB
  refine le_trans ?_ (sum_le_integral_po ν2 (C := 4 * 1 * 1)
    (fun j => abs_chebRem_le ν3 (abs_phi2_le K _ j 0 0) (abs_psi3_le m2 m3 _ _ _ j 0 0))
    (fun j => chebRem_nonneg ν3 (phi2_anti K _ j 0 0) (psi3_mono m2 m3 _ _ _ j 0 0))
    (Finset.range (K.toNat + 1)))
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (pmass_nonneg ν2 j)
  refine chebRem_ge (abs_phi2_le K _ j 0 0) (abs_psi3_le m2 m3 _ _ _ j 0 0)
    (phi2_anti K _ j 0 0) (psi3_mono m2 m3 _ _ _ j 0 0) _ _
    (fun w w' _ => prangeLo_nonneg _ _ _ _) (fun w w' hlt => ?_)
    (fun w w' _ => Finset.sum_nonneg fun _ _ => v01Lo_nonneg _ _ _ _ _ _ _ _)
    (fun w w' hlt => ?_) (WT + 1)
  · rw [phi2_sub K _ j 0 0 hlt.le]
    simp only [Nat.cast_zero, sub_zero]
    exact prangeLo_le (tsub_le_tsub_right (tsub_le_tsub_right hA1 ν2) ν3)
      (tsub_le_tsub_right (tsub_le_tsub_right hA2 ν2) ν3) _ _
  · rw [psi3_sub m2 m3 _ _ _ j 0 0 hlt.le]
    simp only [Nat.cast_zero, sub_zero]
    exact Finset.sum_le_sum fun y _ => v01Lo_le (tsub_le_tsub_right h21 ν2)
      (tsub_le_tsub_right h31 ν3) (tsub_le_tsub_right h32 ν3) hU1 hU2 _ _

theorem T3Lo_le (K m2 m3 : ℤ) {B : MeanBox} {A a2 a3 U : ℝ≥0} (hB : B.Mem A a2 a3 U)
    (ν2 ν3 ν23 : ℝ≥0) (WT : ℕ) :
    T3Lo K m2 m3 B ν2 ν3 ν23 WT ≤ T3 K m2 m3 A a2 a3 U ν2 ν3 ν23 := by
  obtain ⟨hA1, hA2, h21, h22, h31, h32, hU1, hU2⟩ := hB
  set R : ℕ → ℕ → ℝ := fun j2 j3 => chebRem ν23 (phi2 K (A - ν2 - ν3 - ν23) j2 j3 0)
    (psi23 m2 m3 (a2 - ν2) (a3 - ν3) (U - ν23) j2 j3 0) with hR
  have bR : ∀ j2 j3, |R j2 j3| ≤ 4 * 1 * 1 := fun j2 j3 =>
    abs_chebRem_le ν23 (abs_phi2_le K _ j2 j3 0) (abs_psi23_le m2 m3 _ _ _ j2 j3 0)
  have R0 : ∀ j2 j3, 0 ≤ R j2 j3 := fun j2 j3 =>
    chebRem_nonneg ν23 (phi2_anti K _ j2 j3 0) (psi23_mono m2 m3 _ _ _ j2 j3 0)
  have inner : ∀ j2 j3 : ℕ, stepLo ν23 (fun w w' => prangeLo (B.Alo - ν2 - ν3 - ν23)
        (B.Ahi - ν2 - ν3 - ν23) (K - j2 - j3 - w' + 1) (K - j2 - j3 - w))
      (fun w w' => ∑ y ∈ Finset.Ico w w',
        (v10Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23) (B.Uhi - ν23)
            (m2 - j2 - y) (m3 - j3 - y) +
          v01Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
            (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y) +
          v11Lo (B.a2lo - ν2) (B.a2hi - ν2) (B.a3lo - ν3) (B.a3hi - ν3) (B.Ulo - ν23)
            (B.Uhi - ν23) (m2 - j2 - y) (m3 - j3 - y))) WT ≤ R j2 j3 := by
    intro j2 j3
    refine chebRem_ge (abs_phi2_le K _ j2 j3 0) (abs_psi23_le m2 m3 _ _ _ j2 j3 0)
      (phi2_anti K _ j2 j3 0) (psi23_mono m2 m3 _ _ _ j2 j3 0) _ _
      (fun w w' _ => prangeLo_nonneg _ _ _ _) (fun w w' hlt => ?_)
      (fun w w' _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg
        (v10Lo_nonneg _ _ _ _ _ _ _ _) (v01Lo_nonneg _ _ _ _ _ _ _ _))
        (v11Lo_nonneg _ _ _ _ _ _ _ _))
      (fun w w' hlt => ?_) (WT + 1)
    · rw [phi2_sub K _ j2 j3 0 hlt.le]
      simp only [Nat.cast_zero, sub_zero]
      exact prangeLo_le
        (tsub_le_tsub_right (tsub_le_tsub_right (tsub_le_tsub_right hA1 ν2) ν3) ν23)
        (tsub_le_tsub_right (tsub_le_tsub_right (tsub_le_tsub_right hA2 ν2) ν3) ν23) _ _
    · rw [psi23_sub m2 m3 _ _ _ j2 j3 0 hlt.le]
      simp only [Nat.cast_zero, sub_zero]
      have a1 := tsub_le_tsub_right h21 ν2
      have a2' := tsub_le_tsub_right h22 ν2
      have b1 := tsub_le_tsub_right h31 ν3
      have b2 := tsub_le_tsub_right h32 ν3
      have s1 := tsub_le_tsub_right hU1 ν23
      have s2 := tsub_le_tsub_right hU2 ν23
      exact Finset.sum_le_sum fun y _ => add_le_add (add_le_add (v10Lo_le a1 a2' b1 s1 s2 _ _)
        (v01Lo_le a1 b1 b2 s1 s2 _ _)) (v11Lo_le a1 a2' b1 b2 s1 s2 _ _)
  unfold T3Lo T3
  calc _ = ∑ j2 ∈ Finset.range (K.toNat + 1), pmass ν2 j2 * ∑ j3 ∈ Finset.range (K.toNat + 1),
        pmass ν3 j3 * stepLo ν23 _ _ WT := by
          refine Finset.sum_congr rfl fun j2 _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j3 _ => by ring
    _ ≤ ∑ j2 ∈ Finset.range (K.toNat + 1), pmass ν2 j2 *
        ∫ j3, R j2 j3 ∂poissonMeasure ν3 := by
          refine Finset.sum_le_sum fun j2 _ => mul_le_mul_of_nonneg_left ?_ (pmass_nonneg ν2 j2)
          refine le_trans (Finset.sum_le_sum fun j3 _ =>
            mul_le_mul_of_nonneg_left (inner j2 j3) (pmass_nonneg ν3 j3)) ?_
          exact sum_le_integral_po ν3 (bR j2) (R0 j2) _
    _ ≤ ∫ j2, ∫ j3, R j2 j3 ∂poissonMeasure ν3 ∂poissonMeasure ν2 :=
          sum_le_integral_po ν2 (fun j2 => abs_integral_le fun j3 => bR j2 j3)
            (fun j2 => integral_nonneg fun j3 => R0 j2 j3) _

/-- **Corollary O3 (interval form)**: at every point `(A, a₂, a₃, U)` of the box, with exact shared
means `ν` below the private ones, `DcovLo ≤ Φ(0) - Φ(ν)`. -/
theorem harris_loss_box (K m2 m3 : ℤ) {B : MeanBox} {A a2 a3 U ν2 ν3 ν23 : ℝ≥0}
    (hB : B.Mem A a2 a3 U) (hA : ν2 + ν3 + ν23 ≤ A) (h2 : ν2 ≤ a2) (h3 : ν3 ≤ a3)
    (h23 : ν23 ≤ U) (WT : ℕ) :
    DcovLo K m2 m3 B ν2 ν3 ν23 WT ≤
      PhiNu K m2 m3 A a2 a3 U 0 0 0 - PhiNu K m2 m3 A a2 a3 U ν2 ν3 ν23 := by
  rw [harris_loss K m2 m3 hA h2 h3 h23, DcovLo]
  exact add_le_add (add_le_add (T1Lo_le K m2 m3 hB ν2 WT) (T2Lo_le K m2 m3 hB ν2 ν3 WT))
    (T3Lo_le K m2 m3 hB ν2 ν3 ν23 WT)

theorem DcovLo_nonneg (K m2 m3 : ℤ) (B : MeanBox) (ν2 ν3 ν23 : ℝ≥0) (WT : ℕ) :
    0 ≤ DcovLo K m2 m3 B ν2 ν3 ν23 WT := by
  have hs : ∀ (ε : ℝ≥0) (r v : ℕ → ℕ → ℝ), (∀ w w', 0 ≤ r w w') → (∀ w w', 0 ≤ v w w') →
      0 ≤ stepLo ε r v WT := fun ε r v hr hv =>
    Finset.sum_nonneg fun w' _ => Finset.sum_nonneg fun w _ =>
      mul_nonneg (mul_nonneg (pmass_nonneg _ _) (pmass_nonneg _ _)) (mul_nonneg (hr _ _) (hv _ _))
  refine add_nonneg (add_nonneg ?_ ?_) ?_
  · exact hs _ _ _ (fun _ _ => prangeLo_nonneg _ _ _ _)
      (fun _ _ => Finset.sum_nonneg fun _ _ => v10Lo_nonneg _ _ _ _ _ _ _ _)
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (pmass_nonneg _ _)
      (hs _ _ _ (fun _ _ => prangeLo_nonneg _ _ _ _)
        (fun _ _ => Finset.sum_nonneg fun _ _ => v01Lo_nonneg _ _ _ _ _ _ _ _))
  · exact Finset.sum_nonneg fun j2 _ => Finset.sum_nonneg fun j3 _ =>
      mul_nonneg (mul_nonneg (pmass_nonneg _ _) (pmass_nonneg _ _))
        (hs _ _ _ (fun _ _ => prangeLo_nonneg _ _ _ _)
          (fun _ _ => Finset.sum_nonneg fun _ _ => add_nonneg (add_nonneg
            (v10Lo_nonneg _ _ _ _ _ _ _ _) (v01Lo_nonneg _ _ _ _ _ _ _ _))
            (v11Lo_nonneg _ _ _ _ _ _ _ _)))

end

end TSPConstantL2.Overlap
