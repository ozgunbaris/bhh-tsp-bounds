/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.FcDeriv
import TSPConstantL2.Gap2.LensHess
import TSPConstant.Num.ElemSound.Trig

/-!
# Lens jets: the half-angle of an arc over a box (Proposition H of `README_A2a.md`)

`angH ρ r R` is the half-angle of the arc `{x : |x| = ρ, |x - p| ≤ R}`, `|p| = r`: `π` when
`ρ + r ≤ R` (whole circle), `0` when `R < |ρ - r|` (empty arc), and `arccos C` with
`C = cC ρ r R = (ρ² + r² - R²)/(2ρr)` otherwise. This file proves:

* `angH_eq_arccos`: `angH = arccos C` for `ρ, r > 0`, `R ≥ 0`; `angH_mono_R`: `angH` is
  nondecreasing in `R`;
* `angH_eq_two_arctan`: `angH = 2 arctan z` with `z² = (R + r - ρ)(R + ρ - r)/((ρ + r - R)(ρ + r + R))`
  on nonempty arcs that are not the whole circle;
* the extremes over a box: `angH_corner_lo` (the smallest angle is at a corner with positive
  coordinates when every arc is nonempty), `angH_exit` and `angH_edge` (the largest angle is on the
  lower edges, at an end of an edge with a certified sign of the edge derivative, or below the edge
  maximum `angH_le_crit`).
-/

open Set Filter Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

namespace Lens

/-! ## Definitions -/

/-- `C = (ρ² + r² - R²)/(2ρr)`, the cosine of the half-angle. -/
def cC (ρ r R : ℝ) : ℝ := (ρ ^ 2 + r ^ 2 - R ^ 2) / (2 * ρ * r)

/-- The half-angle of the arc of `|x| = ρ` in the closed disc of radius `R` about a point at
distance `r`: `π` (whole circle), `0` (empty arc) or `arccos C`. -/
def angH (ρ r R : ℝ) : ℝ :=
  if ρ + r ≤ R then Real.pi else if R < |ρ - r| then 0 else Real.arccos (cC ρ r R)

/-- `tan(H/2)` as a function of `C = cos H`. -/
def tz (c : ℝ) : ℝ := √((1 - c) / (1 + c))

theorem cC_comm (ρ r R : ℝ) : cC r ρ R = cC ρ r R := by unfold cC; ring_nf

theorem angH_comm (ρ r R : ℝ) : angH r ρ R = angH ρ r R := by
  unfold angH; rw [add_comm, abs_sub_comm, cC_comm]

theorem angH_nonneg (ρ r R : ℝ) : 0 ≤ angH ρ r R := by
  unfold angH; split_ifs
  · exact Real.pi_pos.le
  · exact le_rfl
  · exact Real.arccos_nonneg _

theorem angH_le_pi (ρ r R : ℝ) : angH ρ r R ≤ Real.pi := by
  unfold angH; split_ifs
  · exact le_rfl
  · exact Real.pi_pos.le
  · exact Real.arccos_le_pi _

theorem angH_of_whole {ρ r R : ℝ} (h : ρ + r ≤ R) : angH ρ r R = Real.pi := by
  unfold angH; rw [if_pos h]

theorem angH_of_empty {ρ r R : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (h : R < |ρ - r|) :
    angH ρ r R = 0 := by
  have : ¬ ρ + r ≤ R := by
    intro h'; rcases abs_cases (ρ - r) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h <;> linarith
  unfold angH; rw [if_neg this, if_pos h]

theorem angH_of_mid {ρ r R : ℝ} (h1 : |ρ - r| ≤ R) (h2 : R < ρ + r) :
    angH ρ r R = Real.arccos (cC ρ r R) := by
  unfold angH; rw [if_neg (not_le.2 h2), if_neg (not_lt.2 h1)]

/-- Positive radii on a nonempty arc that is not the whole circle. -/
theorem pos_of_mid {ρ r R : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (h1 : |ρ - r| ≤ R) (h2 : R < ρ + r) :
    0 < ρ ∧ 0 < r := by
  constructor
  · rcases hρ.lt_or_eq with h | h
    · exact h
    · subst h; rw [zero_sub, abs_neg, abs_of_nonneg hr] at h1; linarith
  · rcases hr.lt_or_eq with h | h
    · exact h
    · subst h; rw [sub_zero, abs_of_nonneg hρ] at h1; linarith

theorem cC_le_neg_one {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R) (h : ρ + r ≤ R) :
    cC ρ r R ≤ -1 := by
  unfold cC; rw [div_le_iff₀ (by positivity)]; nlinarith

theorem one_le_cC {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h : R ^ 2 ≤ (ρ - r) ^ 2) :
    1 ≤ cC ρ r R := by
  unfold cC; rw [le_div_iff₀ (by positivity)]; nlinarith

/-- `angH = arccos C` for positive radii and `R ≥ 0`. -/
theorem angH_eq_arccos {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hR : 0 ≤ R) :
    angH ρ r R = Real.arccos (cC ρ r R) := by
  unfold angH
  split_ifs with h1 h2
  · exact (Real.arccos_of_le_neg_one (cC_le_neg_one hρ hr hR h1)).symm
  · refine (Real.arccos_of_one_le (one_le_cC hρ hr ?_)).symm
    have := sq_le_sq' (by linarith [abs_nonneg (ρ - r)]) h2.le
    rwa [sq_abs] at this
  · rfl

/-- `angH` is nondecreasing in `R`. -/
theorem angH_mono_R {ρ r R R' : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (h : R ≤ R') :
    angH ρ r R ≤ angH ρ r R' := by
  by_cases hw : ρ + r ≤ R'
  · rw [angH_of_whole hw]; exact angH_le_pi _ _ _
  by_cases he : R < |ρ - r|
  · rw [angH_of_empty hρ hr he]; exact angH_nonneg _ _ _
  push Not at hw he
  have hw' : R < ρ + r := lt_of_le_of_lt h hw
  have he' : |ρ - r| ≤ R' := he.trans h
  rw [angH_of_mid he hw', angH_of_mid he' hw]
  obtain ⟨hρ0, hr0⟩ := pos_of_mid hρ hr he hw'
  have hR0 : 0 ≤ R := (abs_nonneg _).trans he
  apply Real.arccos_le_arccos
  unfold cC
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-! ## `angH` as `2 arctan z` -/

/-- `(1 - C)/(1 + C)` in factored form. -/
theorem tz_sq_eq {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h2 : R < ρ + r) (hR : 0 ≤ R) :
    (1 - cC ρ r R) / (1 + cC ρ r R) =
      (R + r - ρ) * (R + ρ - r) / ((ρ + r - R) * (ρ + r + R)) := by
  have hd : (2 * ρ * r) ≠ 0 := by positivity
  have e1 : 1 - cC ρ r R = (R + r - ρ) * (R + ρ - r) / (2 * ρ * r) := by
    unfold cC; field_simp; ring
  have e2 : 1 + cC ρ r R = (ρ + r - R) * (ρ + r + R) / (2 * ρ * r) := by
    unfold cC; field_simp; ring
  rw [e1, e2, div_div_div_cancel_right₀ hd]

theorem neg_one_lt_cC {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h2 : R < ρ + r) (hR : 0 ≤ R) :
    -1 < cC ρ r R := by
  unfold cC; rw [lt_div_iff₀ (by positivity)]; nlinarith

theorem cC_le_one {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h1 : |ρ - r| ≤ R) : cC ρ r R ≤ 1 := by
  unfold cC; rw [div_le_iff₀ (by positivity)]
  have := sq_le_sq' (by linarith [abs_nonneg (ρ - r), neg_abs_le (ρ - r)]) h1
  rw [sq_abs] at this
  nlinarith

/-- `angH = 2 arctan √((1 - C)/(1 + C))` on a nonempty arc that is not the whole circle. -/
theorem angH_eq_two_arctan {ρ r R : ℝ} (hρ : 0 ≤ ρ) (hr : 0 ≤ r) (h1 : |ρ - r| ≤ R)
    (h2 : R < ρ + r) : angH ρ r R = 2 * Real.arctan (tz (cC ρ r R)) := by
  obtain ⟨hρ0, hr0⟩ := pos_of_mid hρ hr h1 h2
  have hR : 0 ≤ R := (abs_nonneg _).trans h1
  rw [angH_of_mid h1 h2, Elem.WP_N2a.arccos_eq_two_mul_arctan (neg_one_lt_cC hρ0 hr0 h2 hR)
    (cC_le_one hρ0 hr0 h1)]
  rfl

/-- `tan(H/2)` in factored form. -/
theorem tz_cC_eq {ρ r R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (h2 : R < ρ + r) (hR : 0 ≤ R) :
    tz (cC ρ r R) = √((R + r - ρ) * (R + ρ - r) / ((ρ + r - R) * (ρ + r + R))) := by
  unfold tz; rw [tz_sq_eq hρ hr h2 hR]

/-! ## Comparisons of `C` -/

/-- Along one radius, `C` is at most its larger end value (convex or increasing). -/
theorem cC_le_ends {p q ρ r R : ℝ} (hp : 0 < p) (hpρ : p ≤ ρ) (hρq : ρ ≤ q) (hr : 0 < r) :
    cC ρ r R ≤ cC p r R ∨ cC ρ r R ≤ cC q r R := by
  have hρ : 0 < ρ := hp.trans_le hpρ
  have hq : 0 < q := hρ.trans_le hρq
  unfold cC
  by_cases h : r ^ 2 - R ^ 2 ≤ ρ * q
  · right
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hρq) (sub_nonneg.2 h), hr.le]
  · left
    push Not at h
    have h' : ρ * p ≤ ρ * q := mul_le_mul_of_nonneg_left (hpρ.trans hρq) hρ.le
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hpρ) (sub_nonneg.2 (h'.trans h.le)), hr.le]

/-- When `r ≤ R`, `C` increases along the other radius. -/
theorem cC_le_right {ρ q r R : ℝ} (hρ : 0 < ρ) (hρq : ρ ≤ q) (hr : 0 < r)
    (hrR : r ^ 2 ≤ R ^ 2) : cC ρ r R ≤ cC q r R := by
  have hq : 0 < q := hρ.trans_le hρq
  unfold cC
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 hρq) (sub_nonneg.2 hrR), mul_pos hρ hq, hr.le,
    mul_nonneg (mul_nonneg (sub_nonneg.2 hρq) (mul_pos hρ hq).le) hr.le]

/-- Scaling both radii by `k ∈ (0, 1]` lowers `C`. -/
theorem cC_scale_le {ρ r R k : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hk : 0 < k) (hk1 : k ≤ 1) :
    cC (k * ρ) (k * r) R ≤ cC ρ r R := by
  unfold cC
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hk2 : k ^ 2 ≤ 1 := by nlinarith
  have : 0 ≤ (1 - k ^ 2) * R ^ 2 * (2 * ρ * r) := by
    apply mul_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
  nlinarith

/-- Along an edge on which `w² + (R - v)(R + v) ≥ 0`, `C` increases. -/
theorem cC_edge_up {v wl w R : ℝ} (hv : 0 < v) (hwl : 0 < wl) (hw : wl ≤ w)
    (hg : 0 ≤ wl ^ 2 + (R - v) * (R + v)) : cC v wl R ≤ cC v w R := by
  have hw0 : 0 < w := hwl.trans_le hw
  unfold cC
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : v ^ 2 - R ^ 2 ≤ wl * w := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 h1), hv.le]

/-- Along an edge on which `w² + (R - v)(R + v) ≤ 0`, `C` decreases. -/
theorem cC_edge_dn {v w wh R : ℝ} (hv : 0 < v) (hw0 : 0 < w) (hw : w ≤ wh)
    (hg : wh ^ 2 + (R - v) * (R + v) ≤ 0) : cC v wh R ≤ cC v w R := by
  have hwh : 0 < wh := hw0.trans_le hw
  unfold cC
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : w * wh ≤ v ^ 2 - R ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 hw) (sub_nonneg.2 h1), hv.le]

/-- The edge minimum of `C`: `√(v² - R²)/v ≤ C` for `R² ≤ v²`. -/
theorem cC_ge_crit {v w R : ℝ} (hv : 0 < v) (hw : 0 < w) (hRv : R ^ 2 ≤ v ^ 2) :
    √(v ^ 2 - R ^ 2) / v ≤ cC v w R := by
  set k := √(v ^ 2 - R ^ 2) with hk
  have hk2 : k ^ 2 = v ^ 2 - R ^ 2 := Real.sq_sqrt (by linarith)
  unfold cC
  rw [div_le_div_iff₀ hv (by positivity)]
  nlinarith [sq_nonneg (w - k)]

/-! ## Comparisons of `angH` -/

/-- A smaller `C` gives a larger angle (positive radii, `R ≥ 0`). -/
theorem angH_le_of_cC {ρ r ρ' r' R : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hρ' : 0 < ρ') (hr' : 0 < r')
    (hR : 0 ≤ R) (h : cC ρ' r' R ≤ cC ρ r R) : angH ρ r R ≤ angH ρ' r' R := by
  rw [angH_eq_arccos hρ hr hR, angH_eq_arccos hρ' hr' hR]
  exact Real.arccos_le_arccos h

/-- The edge maximum of the angle: on the line where one radius is `v ≥ R ≥ 0`,
`angH ≤ 2 arctan (R/(v + √(v² - R²)))`. -/
theorem angH_le_crit {v w R : ℝ} (hw : 0 < w) (hR : 0 ≤ R) (hRv : R ≤ v) :
    angH v w R ≤ 2 * Real.arctan (R / (v + √(v ^ 2 - R ^ 2))) := by
  have hv0 : 0 ≤ v := hR.trans hRv
  rcases hv0.lt_or_eq with hv | hv
  swap
  · subst hv
    have : R = 0 := le_antisymm hRv hR
    subst this
    rw [angH_of_empty le_rfl hw.le (by rw [zero_sub, abs_neg, abs_of_pos hw]; exact hw)]
    simp
  set k := √(v ^ 2 - R ^ 2) with hk
  have hk0 : 0 ≤ k := Real.sqrt_nonneg _
  have hk2 : k ^ 2 = v ^ 2 - R ^ 2 := Real.sq_sqrt (by nlinarith)
  have hkv : k ≤ v := by nlinarith
  rw [angH_eq_arccos hv hw hR]
  have h1 : Real.arccos (cC v w R) ≤ Real.arccos (k / v) :=
    Real.arccos_le_arccos (cC_ge_crit hv hw (by nlinarith))
  have hm1 : -1 < k / v := by
    have : 0 ≤ k / v := div_nonneg hk0 hv.le
    linarith
  have hle1 : k / v ≤ 1 := (div_le_one hv).2 hkv
  rw [Elem.WP_N2a.arccos_eq_two_mul_arctan hm1 hle1] at h1
  have e : √((1 - k / v) / (1 + k / v)) = R / (v + k) := by
    have hvk : 0 < v + k := by linarith
    have e1 : (1 - k / v) / (1 + k / v) = (R / (v + k)) ^ 2 := by
      field_simp
      nlinarith
    rw [e1, Real.sqrt_sq (div_nonneg hR hvk.le)]
  rwa [e] at h1

/-! ## Proposition H over a box -/

/-- **Lower end**: when every arc of the box is nonempty (`ρh - rl ≤ R`, `rh - ρl ≤ R`), a corner
with positive coordinates has an angle at most that of a point with positive radii. -/
theorem angH_corner_lo {ρl ρh rl rh R ρ r : ℝ} (hρl : 0 ≤ ρl) (hrl : 0 ≤ rl)
    (hρ : ρ ∈ Icc ρl ρh) (hr : r ∈ Icc rl rh) (hρ0 : 0 < ρ) (hr0 : 0 < r) (hR : 0 ≤ R)
    (h1 : ρh - rl ≤ R) (h2 : rh - ρl ≤ R) :
    (0 < ρl ∧ 0 < rl ∧ angH ρl rl R ≤ angH ρ r R) ∨ (0 < ρl ∧ angH ρl rh R ≤ angH ρ r R) ∨
      (0 < rl ∧ angH ρh rl R ≤ angH ρ r R) ∨ angH ρh rh R ≤ angH ρ r R := by
  have hρh : 0 < ρh := hρ0.trans_le hρ.2
  have hrh : 0 < rh := hr0.trans_le hr.2
  -- step in `ρ` at fixed `r`: a value `x ∈ {ρl, ρh}`, `x > 0`, with `C(ρ, r) ≤ C(x, r)`
  have stepρ : (0 < ρl ∧ cC ρ r R ≤ cC ρl r R) ∨ cC ρ r R ≤ cC ρh r R := by
    rcases hρl.lt_or_eq with hpl | hpl
    · rcases cC_le_ends hpl hρ.1 hρ.2 hr0 with h | h
      · exact Or.inl ⟨hpl, h⟩
      · exact Or.inr h
    · right
      refine cC_le_right hρ0 hρ.2 hr0 ?_
      have : r ≤ R := by rw [← hpl] at h2; linarith [hr.2]
      nlinarith
  -- step in `r` at fixed `x`
  have stepr : ∀ x, 0 < x → x ≤ ρh → (0 < rl ∧ cC x r R ≤ cC x rl R) ∨ cC x r R ≤ cC x rh R := by
    intro x hx hxh
    rcases hrl.lt_or_eq with hql | hql
    · rcases cC_le_ends (R := R) hql hr.1 hr.2 hx with h | h
      · left; refine ⟨hql, ?_⟩; rw [cC_comm x r, cC_comm x rl] at h; exact h
      · right; rw [cC_comm x r, cC_comm x rh] at h; exact h
    · right
      have h' := cC_le_right (R := R) hr0 hr.2 hx (by
        have : x ≤ R := by rw [← hql] at h1; linarith
        nlinarith)
      rw [cC_comm x r, cC_comm x rh] at h'; exact h'
  have conv : ∀ x y, 0 < x → 0 < y → cC ρ r R ≤ cC x y R → angH x y R ≤ angH ρ r R :=
    fun x y hx hy h => angH_le_of_cC hx hy hρ0 hr0 hR h
  rcases stepρ with ⟨hpl, hA⟩ | hA
  · rcases stepr ρl hpl (hρ.1.trans hρ.2) with ⟨hql, hB⟩ | hB
    · exact Or.inl ⟨hpl, hql, conv _ _ hpl hql (hA.trans hB)⟩
    · exact Or.inr (Or.inl ⟨hpl, conv _ _ hpl hrh (hA.trans hB)⟩)
  · rcases stepr ρh hρh le_rfl with ⟨hql, hB⟩ | hB
    · exact Or.inr (Or.inr (Or.inl ⟨hql, conv _ _ hρh hql (hA.trans hB)⟩))
    · exact Or.inr (Or.inr (Or.inr (conv _ _ hρh hrh (hA.trans hB))))

/-- **Upper end, first step**: scaling a point toward the origin until it meets a lower edge of the
box does not lower the angle. -/
theorem angH_exit {ρl ρh rl rh R ρ r : ℝ} (hρl : 0 ≤ ρl) (hrl : 0 ≤ rl) (hρ : ρ ∈ Icc ρl ρh)
    (hr : r ∈ Icc rl rh) (hρ0 : 0 < ρ) (hr0 : 0 < r) (hR : 0 ≤ R) :
    (ρl = 0 ∧ rl = 0) ∨ (0 < ρl ∧ ∃ w ∈ Icc rl rh, 0 < w ∧ angH ρ r R ≤ angH ρl w R) ∨
      (0 < rl ∧ ∃ w ∈ Icc ρl ρh, 0 < w ∧ angH ρ r R ≤ angH w rl R) := by
  rcases hρl.lt_or_eq with hpl | hpl
  swap
  · rcases hrl.lt_or_eq with hql | hql
    · -- exit through the edge `r = rl`
      right; right
      refine ⟨hql, rl / r * ρ, ⟨?_, ?_⟩, by positivity, ?_⟩
      · rw [← hpl]; positivity
      · have : rl / r ≤ 1 := (div_le_one hr0).2 hr.1
        nlinarith [hρ.2]
      · have hk1 : rl / r ≤ 1 := (div_le_one hr0).2 hr.1
        have e : rl = rl / r * r := by field_simp
        have := cC_scale_le (R := R) hρ0 hr0 (by positivity) hk1
        rw [← e] at this
        exact angH_le_of_cC hρ0 hr0 (by positivity) hql hR this
    · exact Or.inl ⟨hpl.symm, hql.symm⟩
  · by_cases hcmp : rl / r ≤ ρl / ρ
    · right; left
      have hk1 : ρl / ρ ≤ 1 := (div_le_one hρ0).2 hρ.1
      refine ⟨hpl, ρl / ρ * r, ⟨?_, ?_⟩, by positivity, ?_⟩
      · have : rl / r * r ≤ ρl / ρ * r := mul_le_mul_of_nonneg_right hcmp hr0.le
        rwa [div_mul_cancel₀ _ hr0.ne'] at this
      · nlinarith [hr.2]
      · have e : ρl = ρl / ρ * ρ := by field_simp
        have := cC_scale_le (R := R) hρ0 hr0 (by positivity) hk1
        rw [← e] at this
        exact angH_le_of_cC hρ0 hr0 hpl (by positivity) hR this
    · push Not at hcmp
      have hql : 0 < rl := by
        by_contra h; push Not at h
        have : rl / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hr0.le
        have : 0 < ρl / ρ := by positivity
        linarith
      right; right
      have hk1 : rl / r ≤ 1 := (div_le_one hr0).2 hr.1
      refine ⟨hql, rl / r * ρ, ⟨?_, ?_⟩, by positivity, ?_⟩
      · have : ρl / ρ * ρ ≤ rl / r * ρ := mul_le_mul_of_nonneg_right hcmp.le hρ0.le
        rwa [div_mul_cancel₀ _ hρ0.ne'] at this
      · nlinarith [hρ.2]
      · have e : rl = rl / r * r := by field_simp
        have := cC_scale_le (R := R) hρ0 hr0 (by positivity) hk1
        rw [← e] at this
        exact angH_le_of_cC hρ0 hr0 (by positivity) hql hR this

/-- **Upper end, second step**: on an edge where one radius is `v > 0` and the other runs over
`[wl, wh]`, a certified sign of the edge derivative puts the largest angle at an end. -/
theorem angH_edge {v wl wh w R : ℝ} (hv : 0 < v) (hw : w ∈ Icc wl wh) (hw0 : 0 < w)
    (hwl : 0 ≤ wl) (hR : 0 ≤ R) :
    ((∀ x ∈ Icc wl wh, 0 ≤ x ^ 2 + (R - v) * (R + v)) → angH v w R ≤ angH v wl R) ∧
      ((∀ x ∈ Icc wl wh, x ^ 2 + (R - v) * (R + v) ≤ 0) → angH v w R ≤ angH v wh R) := by
  constructor
  · intro hg
    have g0 := hg wl ⟨le_rfl, hw.1.trans hw.2⟩
    rcases hwl.lt_or_eq with hwl' | hwl'
    · exact angH_le_of_cC hv hw0 hv hwl' hR (cC_edge_up hv hwl' hw.1 g0)
    · subst hwl'
      have : v ≤ R := by nlinarith
      rw [angH_of_whole (ρ := v) (r := 0) (by linarith)]
      exact angH_le_pi _ _ _
  · intro hg
    have g0 := hg wh ⟨hw.1.trans hw.2, le_rfl⟩
    exact angH_le_of_cC hv hw0 hv (hw0.trans_le hw.2) hR (cC_edge_dn hv hw0 hw.2 g0)

end Lens

end Gap2

end

end TSPConstantL2
