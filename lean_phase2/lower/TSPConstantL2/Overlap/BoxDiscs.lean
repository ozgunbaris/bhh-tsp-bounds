/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Discs
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Lemma O4(c): the discs that serve a whole correction box and a whole far piece (`p = 0`)

Statement O4(c) of `lean_lower2/PLAN.md` Section 3.3 (Lemma O4(c) of
`gap2/overlap/DESIGN_OVERLAP.md` with the correction of check A2: radius `|q_o| Δφ/2` in `B₂^out`;
Section 4.7 of the proof note).

Radius function `g_{r₃}(q) = (q - c - t)/κ - r₃` (`gR`, equal to `Gap2.wR κ c t q r₃`), `0 < κ ≤ 1`.
Configuration `p₃ = r₃ e(0)`, `p₂ = (r₃ - s) e(φ)` with `r₃ ∈ [r₃^lo, r₃^hi]`, `s ∈ [s^lo, s^hi]`,
`φ ∈ [φ^lo, φ^hi]`; far point `x = (r₃ + u) e(θ)` with `u ∈ [u_a, u_b]`, `θ ∈ [θ_a, θ_b]`. Centres
`r₃^c`, `φ^c`, `θ^c` and widths `h`, `Δφ`, `Δθ`. Then (`Xs_subset`, `subset_Xe`, `B2in_subset`,
`subset_B2out`, `B3in_subset`, `subset_B3out`, `discO_bounds`):
* `X_s = B(x_c, g_{r₃^lo}(r₃^lo + u_a) - h/2 - (r₃^c + u_a) Δθ/2) ⊆ X = B(x, g_{r₃}(r₃ + u))`,
  `x_c = (r₃^c + u_a) e(θ^c)`;
* `X ⊆ X_e = B(x_c, g_{r₃^hi}(r₃^hi + u_b) + h/2 + (u_b - u_a) + (r₃^c + u_a) Δθ/2)`;
* `B₂^in = B(q_i e(φ^c), g_{r₃^lo}(r₃^lo - s^hi) - h/2 - q_i Δφ/2) ⊆ B₂`, `q_i = r₃^c - s^hi ≥ 0`;
* `B₂ ⊆ B₂^out = B(q_o e(φ^c), g_{r₃^hi}(r₃^hi - s^lo) + h/2 + |q_o| Δφ/2)`, `q_o = r₃^c - s^lo`;
* `B(r₃^c e(0), g_{r₃^lo}(r₃^lo) - h/2) ⊆ B₃ ⊆ B(r₃^c e(0), g_{r₃^hi}(r₃^hi) + h/2)`;
* `B(o, r₃^lo) ⊆ O ⊆ B(o, r₃^hi)`, `B(o, r₃^lo - s^hi) ⊆ B(o, r₂) ⊆ B(o, r₃^hi - s^lo)`.

The proof uses `|e(θ) - e(θ')| ≤ |θ - θ'|` (`ed_ePt_le`, from `cos x ≥ 1 - x²/2`), Lemma O4(a) and
O4(b). In place of the design's piecewise linear minimum it uses `|r₃ - r₃^c| ≤ h/2` and the
monotonicity of `g_{r₃}(r₃ + v)` in `r₃` (slope `1/κ - 1 ≥ 0`).
-/

open Set

namespace TSPConstantL2.Overlap

noncomputable section

/-- The unit vector `e(θ) = (cos θ, sin θ)`. -/
def ePt (θ : ℝ) : ℝ × ℝ := (Real.cos θ, Real.sin θ)

theorem ePt_norm (θ : ℝ) : (ePt θ).1 ^ 2 + (ePt θ).2 ^ 2 = 1 := Real.cos_sq_add_sin_sq θ

/-- `|e(θ) - e(θ')| ≤ |θ - θ'|`. -/
theorem ed_ePt_le (θ θ' : ℝ) : ed (ePt θ) (ePt θ') ≤ |θ - θ'| := by
  have h1 : (Real.cos θ - Real.cos θ') ^ 2 + (Real.sin θ - Real.sin θ') ^ 2 =
      2 - 2 * Real.cos (θ - θ') := by
    rw [Real.cos_sub]
    nlinarith [Real.cos_sq_add_sin_sq θ, Real.cos_sq_add_sin_sq θ']
  have h2 := Real.one_sub_sq_div_two_le_cos (x := θ - θ')
  unfold ed ePt
  simp only
  rw [h1, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith)

theorem ed_smulPt_same (b : ℝ) (u v : ℝ × ℝ) : ed (smulPt b u) (smulPt b v) = |b| * ed u v := by
  unfold ed smulPt
  simp only
  rw [show (b * u.1 - b * v.1) ^ 2 + (b * u.2 - b * v.2) ^ 2 =
    b ^ 2 * ((u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2) by ring, Real.sqrt_mul (sq_nonneg b),
    Real.sqrt_sq_eq_abs]

/-- `|a e(θ) - b e(θ')| ≤ |a - b| + |b| |θ - θ'|`. -/
theorem ed_polar_le (a b θ θ' : ℝ) :
    ed (smulPt a (ePt θ)) (smulPt b (ePt θ')) ≤ |a - b| + |b| * |θ - θ'| := by
  calc ed (smulPt a (ePt θ)) (smulPt b (ePt θ'))
      ≤ ed (smulPt a (ePt θ)) (smulPt b (ePt θ)) + ed (smulPt b (ePt θ)) (smulPt b (ePt θ')) :=
        ed_triangle _ _ _
    _ ≤ |a - b| + |b| * |θ - θ'| := by
        rw [ed_smulPt a b (ePt_norm θ), ed_smulPt_same]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (ed_ePt_le θ θ') (abs_nonneg b))

/-- The radius `g_{r₃}(q) = (q - c - t)/κ - r₃` (`Gap2.wR κ c t q r₃`). -/
def gR (κ c t r3 q : ℝ) : ℝ := (q - c - t) / κ - r3

theorem le_div_self_of {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 < κ) (hκ1 : κ ≤ 1) : x ≤ x / κ := by
  rw [le_div_iff₀ hκ]; nlinarith

/-- `g_{r₃}(r₃ + v)` is nondecreasing in `r₃` and in `v`. -/
theorem gR_mono {κ c t r3 r3' v v' : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hr : r3 ≤ r3')
    (hv : v ≤ v') : gR κ c t r3 (r3 + v) ≤ gR κ c t r3' (r3' + v') := by
  unfold gR
  have e : (r3' + v' - c - t) / κ - r3' - ((r3 + v - c - t) / κ - r3) =
      ((r3' - r3) + (v' - v)) / κ - (r3' - r3) := by ring
  have h1 := le_div_self_of (x := (r3' - r3) + (v' - v)) (by linarith) hκ hκ1
  linarith

theorem abs_sub_center_le {x lo hi : ℝ} (h1 : lo ≤ x) (h2 : x ≤ hi) :
    |x - (lo + hi) / 2| ≤ (hi - lo) / 2 := by
  rw [abs_le]; constructor <;> linarith

/-- The box `Z` of configurations and the far piece `P` (all hypotheses of Lemma O4(c)). -/
structure BoxPiece where
  r3lo : ℝ
  r3hi : ℝ
  slo : ℝ
  shi : ℝ
  phlo : ℝ
  phhi : ℝ
  ua : ℝ
  ub : ℝ
  tha : ℝ
  thb : ℝ

namespace BoxPiece

variable (Z : BoxPiece)

def r3c : ℝ := (Z.r3lo + Z.r3hi) / 2
def h : ℝ := Z.r3hi - Z.r3lo
def phc : ℝ := (Z.phlo + Z.phhi) / 2
def dph : ℝ := Z.phhi - Z.phlo
def thc : ℝ := (Z.tha + Z.thb) / 2
def dth : ℝ := Z.thb - Z.tha
def xc : ℝ × ℝ := smulPt (Z.r3c + Z.ua) (ePt Z.thc)
def qi : ℝ := Z.r3c - Z.shi
def qo : ℝ := Z.r3c - Z.slo

/-- The inner disc `X_s`. -/
def Xs (κ c t : ℝ) : Set (ℝ × ℝ) :=
  disc Z.xc (gR κ c t Z.r3lo (Z.r3lo + Z.ua) - Z.h / 2 - (Z.r3c + Z.ua) * Z.dth / 2)

/-- The outer disc `X_e`. -/
def Xe (κ c t : ℝ) : Set (ℝ × ℝ) :=
  disc Z.xc (gR κ c t Z.r3hi (Z.r3hi + Z.ub) + Z.h / 2 + (Z.ub - Z.ua) + (Z.r3c + Z.ua) * Z.dth / 2)

/-- `B₂^in`. -/
def B2in (κ c t : ℝ) : Set (ℝ × ℝ) :=
  disc (smulPt Z.qi (ePt Z.phc)) (gR κ c t Z.r3lo (Z.r3lo - Z.shi) - Z.h / 2 - Z.qi * Z.dph / 2)

/-- `B₂^out` (radius with `|q_o|`, check A2). -/
def B2out (κ c t : ℝ) : Set (ℝ × ℝ) :=
  disc (smulPt Z.qo (ePt Z.phc)) (gR κ c t Z.r3hi (Z.r3hi - Z.slo) + Z.h / 2 + |Z.qo| * Z.dph / 2)

/-- `B₃^in`. -/
def B3in (κ c t : ℝ) : Set (ℝ × ℝ) := disc (smulPt Z.r3c (ePt 0)) (gR κ c t Z.r3lo Z.r3lo - Z.h / 2)

/-- `B₃^out`. -/
def B3out (κ c t : ℝ) : Set (ℝ × ℝ) := disc (smulPt Z.r3c (ePt 0)) (gR κ c t Z.r3hi Z.r3hi + Z.h / 2)

/-- The configuration `(r₃, s, φ)` lies in the box and the far point `(r₃ + u) e(θ)` in the piece. -/
structure Mem (r3 s φ u θ : ℝ) : Prop where
  r3_lo : Z.r3lo ≤ r3
  r3_hi : r3 ≤ Z.r3hi
  s_lo : Z.slo ≤ s
  s_hi : s ≤ Z.shi
  ph_lo : Z.phlo ≤ φ
  ph_hi : φ ≤ Z.phhi
  u_lo : Z.ua ≤ u
  u_hi : u ≤ Z.ub
  th_lo : Z.tha ≤ θ
  th_hi : θ ≤ Z.thb

end BoxPiece

open BoxPiece

variable {κ c t : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (Z : BoxPiece) {r3 s φ u θ : ℝ}
include hκ hκ1

/-- **Lemma O4(c), `X_s ⊆ X`.** -/
theorem Xs_subset (hm : Z.Mem r3 s φ u θ) (hc : 0 ≤ Z.r3c + Z.ua) :
    Z.Xs κ c t ⊆ disc (smulPt (r3 + u) (ePt θ)) (gR κ c t r3 (r3 + u)) := by
  have hr := abs_sub_center_le hm.r3_lo hm.r3_hi
  have hθ := abs_sub_center_le hm.th_lo hm.th_hi
  refine (disc_subset_disc_of_le (c := smulPt (r3 + Z.ua) (ePt θ)) ?_).trans
    (disc_ray_mono (ePt_norm θ) (gR κ c t r3) (by linarith [hm.u_lo]) ?_)
  · have hd := ed_polar_le (r3 + Z.ua) (Z.r3c + Z.ua) θ Z.thc
    rw [abs_of_nonneg hc, show r3 + Z.ua - (Z.r3c + Z.ua) = r3 - Z.r3c by ring] at hd
    have hg := gR_mono (c := c) (t := t) hκ hκ1 hm.r3_lo (le_refl Z.ua)
    have h1 : (Z.r3c + Z.ua) * |θ - Z.thc| ≤ (Z.r3c + Z.ua) * Z.dth / 2 := by
      have := mul_le_mul_of_nonneg_left hθ hc
      simp only [thc, dth] at this ⊢; linarith
    simp only [xc, h, r3c] at hd hr h1 ⊢
    linarith
  · simp only [gR]
    have := le_div_self_of (x := u - Z.ua) (by linarith [hm.u_lo]) hκ hκ1
    have e : (r3 + u - c - t) / κ - r3 - ((r3 + Z.ua - c - t) / κ - r3) = (u - Z.ua) / κ := by ring
    linarith

/-- **Lemma O4(c), `X ⊆ X_e`.** -/
theorem subset_Xe (hm : Z.Mem r3 s φ u θ) (hc : 0 ≤ Z.r3c + Z.ua) :
    disc (smulPt (r3 + u) (ePt θ)) (gR κ c t r3 (r3 + u)) ⊆ Z.Xe κ c t := by
  have hr := abs_sub_center_le hm.r3_lo hm.r3_hi
  have hθ := abs_sub_center_le hm.th_lo hm.th_hi
  refine disc_subset_disc_of_ge ?_
  have hd := ed_polar_le (r3 + u) (Z.r3c + Z.ua) θ Z.thc
  rw [abs_of_nonneg hc] at hd
  have hu : |r3 + u - (Z.r3c + Z.ua)| ≤ |r3 - Z.r3c| + (Z.ub - Z.ua) := by
    rw [show r3 + u - (Z.r3c + Z.ua) = (r3 - Z.r3c) + (u - Z.ua) by ring]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_of_nonneg (by linarith [hm.u_lo])]; linarith [hm.u_hi]
  have hg := gR_mono (c := c) (t := t) hκ hκ1 hm.r3_hi hm.u_hi
  have h1 : (Z.r3c + Z.ua) * |θ - Z.thc| ≤ (Z.r3c + Z.ua) * Z.dth / 2 := by
    have := mul_le_mul_of_nonneg_left hθ hc
    simp only [thc, dth] at this ⊢; linarith
  simp only [xc, h, r3c] at hd hr h1 hu ⊢
  show _ ≤ gR κ c t Z.r3hi (Z.r3hi + Z.ub) + Z.h / 2 + (Z.ub - Z.ua) + (Z.r3c + Z.ua) * Z.dth / 2
  simp only [h, r3c]
  linarith

/-- **Lemma O4(c), `B₂^in ⊆ B₂`** (`B₂ = B((r₃ - s) e(φ), g_{r₃}(r₃ - s))`). -/
theorem B2in_subset (hm : Z.Mem r3 s φ u θ) (hq : 0 ≤ Z.qi) :
    Z.B2in κ c t ⊆ disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s)) := by
  have hr := abs_sub_center_le hm.r3_lo hm.r3_hi
  have hφ := abs_sub_center_le hm.ph_lo hm.ph_hi
  refine (disc_subset_disc_of_le (c := smulPt (r3 - Z.shi) (ePt φ)) ?_).trans
    (disc_ray_mono (ePt_norm φ) (gR κ c t r3) (by linarith [hm.s_hi]) ?_)
  · have hd := ed_polar_le (r3 - Z.shi) Z.qi φ Z.phc
    rw [abs_of_nonneg hq, show r3 - Z.shi - Z.qi = r3 - Z.r3c by simp only [qi]; ring] at hd
    have hg : gR κ c t Z.r3lo (Z.r3lo - Z.shi) ≤ gR κ c t r3 (r3 - Z.shi) := by
      have := gR_mono (c := c) (t := t) (v := -Z.shi) (v' := -Z.shi) hκ hκ1 hm.r3_lo le_rfl
      simpa only [sub_eq_add_neg] using this
    have h1 : Z.qi * |φ - Z.phc| ≤ Z.qi * Z.dph / 2 := by
      have := mul_le_mul_of_nonneg_left hφ hq
      simp only [phc, dph] at this ⊢; linarith
    simp only [h, r3c] at hd hr h1 ⊢
    linarith
  · simp only [gR]
    have := le_div_self_of (x := Z.shi - s) (by linarith [hm.s_hi]) hκ hκ1
    have e : (r3 - s - c - t) / κ - r3 - ((r3 - Z.shi - c - t) / κ - r3) = (Z.shi - s) / κ := by
      ring
    linarith

/-- **Lemma O4(c), `B₂ ⊆ B₂^out`.** -/
theorem subset_B2out (hm : Z.Mem r3 s φ u θ) :
    disc (smulPt (r3 - s) (ePt φ)) (gR κ c t r3 (r3 - s)) ⊆ Z.B2out κ c t := by
  have hr := abs_sub_center_le hm.r3_lo hm.r3_hi
  have hφ := abs_sub_center_le hm.ph_lo hm.ph_hi
  refine (disc_ray_mono (q' := r3 - Z.slo) (ePt_norm φ) (gR κ c t r3) (by linarith [hm.s_lo])
    ?_).trans (disc_subset_disc_of_ge ?_)
  · simp only [gR]
    have := le_div_self_of (x := s - Z.slo) (by linarith [hm.s_lo]) hκ hκ1
    have e : (r3 - Z.slo - c - t) / κ - r3 - ((r3 - s - c - t) / κ - r3) = (s - Z.slo) / κ := by
      ring
    linarith
  · have hd := ed_polar_le (r3 - Z.slo) Z.qo φ Z.phc
    rw [show r3 - Z.slo - Z.qo = r3 - Z.r3c by simp only [qo]; ring] at hd
    have hg : gR κ c t r3 (r3 - Z.slo) ≤ gR κ c t Z.r3hi (Z.r3hi - Z.slo) := by
      have := gR_mono (c := c) (t := t) (v := -Z.slo) (v' := -Z.slo) hκ hκ1 hm.r3_hi le_rfl
      simpa only [sub_eq_add_neg] using this
    have h1 : |Z.qo| * |φ - Z.phc| ≤ |Z.qo| * Z.dph / 2 := by
      have := mul_le_mul_of_nonneg_left hφ (abs_nonneg Z.qo)
      simp only [phc, dph] at this ⊢; linarith
    simp only [h, r3c] at hd hr h1 ⊢
    linarith

/-- **Lemma O4(c), `B₃^in ⊆ B₃`** (`B₃ = B(r₃ e(0), g_{r₃}(r₃))`). -/
theorem B3in_subset (hm : Z.Mem r3 s φ u θ) :
    Z.B3in κ c t ⊆ disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3) := by
  have hr := abs_sub_center_le hm.r3_lo hm.r3_hi
  refine disc_subset_disc_of_le ?_
  rw [ed_smulPt r3 Z.r3c (ePt_norm 0)]
  have hg : gR κ c t Z.r3lo Z.r3lo ≤ gR κ c t r3 r3 := by
    have := gR_mono (c := c) (t := t) (v := 0) (v' := 0) hκ hκ1 hm.r3_lo le_rfl
    simpa only [add_zero] using this
  simp only [h, r3c] at hr ⊢
  linarith

/-- **Lemma O4(c), `B₃ ⊆ B₃^out`.** -/
theorem subset_B3out (hm : Z.Mem r3 s φ u θ) :
    disc (smulPt r3 (ePt 0)) (gR κ c t r3 r3) ⊆ Z.B3out κ c t := by
  have hr := abs_sub_center_le hm.r3_lo hm.r3_hi
  refine disc_subset_disc_of_ge ?_
  rw [ed_smulPt r3 Z.r3c (ePt_norm 0)]
  have hg : gR κ c t r3 r3 ≤ gR κ c t Z.r3hi Z.r3hi := by
    have := gR_mono (c := c) (t := t) (v := 0) (v' := 0) hκ hκ1 hm.r3_hi le_rfl
    simpa only [add_zero] using this
  simp only [h, r3c] at hr ⊢
  linarith

omit hκ hκ1 in
/-- **Lemma O4(c), the discs about `o`**: `B(o, r₃^lo) ⊆ B(o, r₃) ⊆ B(o, r₃^hi)` and
`B(o, r₃^lo - s^hi) ⊆ B(o, r₃ - s) ⊆ B(o, r₃^hi - s^lo)`. -/
theorem discO_bounds (hm : Z.Mem r3 s φ u θ) :
    disc (0, 0) Z.r3lo ⊆ disc (0, 0) r3 ∧ disc (0, 0) r3 ⊆ disc (0, 0) Z.r3hi ∧
      disc (0, 0) (Z.r3lo - Z.shi) ⊆ disc (0, 0) (r3 - s) ∧
      disc (0, 0) (r3 - s) ⊆ disc (0, 0) (Z.r3hi - Z.slo) := by
  refine ⟨fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩ <;>
    simp only [disc, mem_setOf_eq] at hq ⊢
  · linarith [hm.r3_lo]
  · linarith [hm.r3_hi]
  · linarith [hm.r3_lo, hm.s_hi]
  · linarith [hm.r3_hi, hm.s_lo]

end

end TSPConstantL2.Overlap
