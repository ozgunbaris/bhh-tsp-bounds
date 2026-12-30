/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma A, calculus part: the derivative of the lens area along `r ↦ (r, a + kr, r + u)`

Mathlib-only part of Lemma A (`Overlap/LemmaA.lean`; Lemma 3.7(f) and Section 4.7 of the proof
note). `lensAc s t ρ` is the arccos form (A.1) of the lens area, equal to the phase-1
`TSPConstant.lensArccos` by definition.

* `lemA_trig`: `α - sin α ≤ k sin(α/2)(π + α)` on `[0, π]` for `k ≥ π²/12`
  (from `sin(α/2) ≥ α/π`, `α - sin α ≤ α³/6`);
* `lemA_deriv_nonneg`: for crossing discs with `ρ ≥ s`, `0 ≤ 2tk(π - β) - 2sα + √P/ρ`
  (`β ≤ π/2 - α/2` and `t ≥ 2s sin(α/2)`, proof note case (iv));
* `hasDerivAt_lensPath`: `d/dr lensAc(r, a + kr, r + u) = 2rα + 2tkβ - √P/ρ` in the crossing regime.
-/

open Set Real

namespace TSPConstantL2.Overlap

noncomputable section


/-! ### The trigonometric inequality -/

/-- `α - sin α ≤ k sin(α/2)(π + α)` on `[0, π]` for `k ≥ π²/12`. -/
theorem lemA_trig {k θ : ℝ} (hk : π ^ 2 / 12 ≤ k) (h0 : 0 ≤ θ) (h1 : θ ≤ π) :
    θ - Real.sin θ ≤ k * Real.sin (θ / 2) * (π + θ) := by
  have hpi := Real.pi_pos
  have hj := Real.mul_le_sin (x := θ / 2) (by linarith) (by linarith)
  have hc := Real.sin_ge_sub_cube h0
  have hs : θ / π ≤ Real.sin (θ / 2) := by
    have e : 2 / π * (θ / 2) = θ / π := by field_simp
    linarith
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have h2 : k * (θ / π) * (π + θ) ≤ k * Real.sin (θ / 2) * (π + θ) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hk0) (by linarith)
  have h3 : θ ^ 3 / 6 ≤ k * (θ / π) * (π + θ) := by
    have e : k * (θ / π) * (π + θ) = θ * (k * (1 + θ / π)) := by field_simp
    rw [e]
    have hq : θ ^ 2 / 6 ≤ k * (1 + θ / π) := by
      have e1 : π ^ 2 / 12 * (1 + θ / π) = π ^ 2 / 12 + π * θ / 12 := by field_simp
      have e2 : π ^ 2 / 12 * (1 + θ / π) ≤ k * (1 + θ / π) :=
        mul_le_mul_of_nonneg_right hk (by positivity)
      nlinarith [mul_nonneg (by linarith : 0 ≤ 2 * θ + π) (by linarith : 0 ≤ π - θ)]
    calc θ ^ 3 / 6 = θ * (θ ^ 2 / 6) := by ring
      _ ≤ θ * (k * (1 + θ / π)) := mul_le_mul_of_nonneg_left hq h0
  linarith

/-! ### The derivative inequality at a crossing configuration -/

/-- The cosine `(ρ² + s² - t²)/(2ρs)` of the half-angle at the centre of the disc of radius `s`. -/
def cosA (s t ρ : ℝ) : ℝ := (ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)

/-- The product `P = (s + t - ρ)(ρ + s - t)(ρ - s + t)(ρ + s + t)` (`√P = 2ρη`, `η` the half chord). -/
def Pq (s t ρ : ℝ) : ℝ := (s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t)

theorem Pq_pos {s t ρ : ℝ} (hs : 0 < s) (ht : 0 < t) (h1 : |s - t| < ρ) (h2 : ρ < s + t) :
    0 < Pq s t ρ := by
  have h := abs_lt.1 h1
  have e1 : 0 < s + t - ρ := by linarith
  have e2 : 0 < ρ + s - t := by linarith
  have e3 : 0 < ρ - s + t := by linarith
  have e4 : 0 < ρ + s + t := by linarith
  unfold Pq; positivity

/-- The arccos form (A.1) of the lens area (phase-1 `TSPConstant.lensArccos`). -/
def lensAc (s t ρ : ℝ) : ℝ :=
  s ^ 2 * Real.arccos ((ρ ^ 2 + s ^ 2 - t ^ 2) / (2 * ρ * s)) +
    t ^ 2 * Real.arccos ((ρ ^ 2 + t ^ 2 - s ^ 2) / (2 * ρ * t)) -
    Real.sqrt ((s + t - ρ) * (ρ + s - t) * (ρ - s + t) * (ρ + s + t)) / 2

/-- `1 - cosA² = P/(2ρs)²`. -/
theorem one_sub_sq_cosA {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    1 - cosA s t ρ ^ 2 = Pq s t ρ / (2 * ρ * s) ^ 2 := by
  unfold cosA Pq
  field_simp
  ring

/-- `√(1 - cosA²) = √P/(2ρs)`. -/
theorem sqrt_one_sub_cosA {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) :
    √(1 - cosA s t ρ ^ 2) = √(Pq s t ρ) / (2 * ρ * s) := by
  rw [one_sub_sq_cosA hs hρ, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem Pq_comm (s t ρ : ℝ) : Pq t s ρ = Pq s t ρ := by unfold Pq; ring

theorem cosA_mem {s t ρ : ℝ} (hs : 0 < s) (hρ : 0 < ρ) (hP : 0 ≤ Pq s t ρ) :
    -1 ≤ cosA s t ρ ∧ cosA s t ρ ≤ 1 := by
  have h := one_sub_sq_cosA (t := t) hs hρ
  have h' : cosA s t ρ ^ 2 ≤ 1 := by
    have : 0 ≤ Pq s t ρ / (2 * ρ * s) ^ 2 := div_nonneg hP (sq_nonneg _)
    linarith
  exact abs_le.1 ((sq_le_one_iff_abs_le_one _).1 h')

/-- **The derivative inequality** (proof note Section 4.7, case (iv)): for crossing discs with
`ρ ≥ s` and `k ≥ π²/12`, `0 ≤ 2tk(π - β) - 2sα + √P/ρ`, `α = arccos(cosA s t ρ)`,
`β = arccos(cosA t s ρ)`. -/
theorem lemA_deriv_nonneg {k s t ρ : ℝ} (hk : π ^ 2 / 12 ≤ k) (hs : 0 < s) (ht : 0 < t)
    (hρs : s ≤ ρ) (h1 : |s - t| < ρ) (h2 : ρ < s + t) :
    0 ≤ 2 * t * k * (π - Real.arccos (cosA t s ρ)) - 2 * s * Real.arccos (cosA s t ρ) +
      √(Pq s t ρ) / ρ := by
  have hρ : 0 < ρ := lt_of_lt_of_le hs hρs
  have hpi := Real.pi_pos
  have hk0 : 0 ≤ k := le_trans (by positivity) hk
  have hP := Pq_pos hs ht h1 h2
  set α := Real.arccos (cosA s t ρ) with hα
  set β := Real.arccos (cosA t s ρ) with hβ
  have hc1 := cosA_mem (t := t) hs hρ hP.le
  have hc2 := cosA_mem (s := t) (t := s) ht hρ (by rw [Pq_comm]; exact hP.le)
  -- sines through `√P`
  have hsinα : Real.sin α = √(Pq s t ρ) / (2 * ρ * s) := by
    rw [hα, Real.sin_arccos, sqrt_one_sub_cosA hs hρ]
  have hsinβ : Real.sin β = √(Pq s t ρ) / (2 * ρ * t) := by
    rw [hβ, Real.sin_arccos, sqrt_one_sub_cosA ht hρ, Pq_comm]
  have hS : √(Pq s t ρ) / ρ = 2 * s * Real.sin α := by
    rw [hsinα]; field_simp
  have htsβ : t * Real.sin β = s * Real.sin α := by
    rw [hsinα, hsinβ]; field_simp
  -- ranges of the angles
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαpi : α ≤ π := Real.arccos_le_pi _
  have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  have hc2pos : 0 < cosA t s ρ := by
    unfold cosA
    apply div_pos _ (by positivity)
    have := mul_le_mul hρs hρs hs.le hρ.le
    have := pow_pos ht 2
    nlinarith
  have hβpi2 : β < π / 2 := Real.arccos_lt_pi_div_two.2 hc2pos
  -- half angle of `α`
  set h := α / 2 with hh
  have hh0 : 0 ≤ h := by rw [hh]; linarith
  have hhpi : h ≤ π / 2 := by rw [hh]; linarith
  have hsinh : 0 ≤ Real.sin h := Real.sin_nonneg_of_nonneg_of_le_pi hh0 (by linarith)
  have hcosh : 0 ≤ Real.cos h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hhpi
  have hα2 : α = 2 * h := by rw [hh]; ring
  have hsin2 : Real.sin α = 2 * Real.sin h * Real.cos h := by rw [hα2, Real.sin_two_mul]
  have hcos2 : Real.cos α = 1 - 2 * Real.sin h ^ 2 := by
    rw [hα2, Real.cos_two_mul]; linarith [Real.sin_sq_add_cos_sq h]
  have hcosα : Real.cos α = cosA s t ρ := Real.cos_arccos hc1.1 hc1.2
  -- `t ≥ 2 s sin(α/2)`
  have hlaw : t ^ 2 = ρ ^ 2 + s ^ 2 - 2 * ρ * s * cosA s t ρ := by
    unfold cosA; field_simp; ring
  have ht2 : 2 * s * Real.sin h ≤ t := by
    have hsq : (2 * s * Real.sin h) ^ 2 ≤ t ^ 2 := by
      have e : (2 * s * Real.sin h) ^ 2 = 2 * s ^ 2 * (1 - cosA s t ρ) := by
        rw [← hcosα, hcos2]; ring
      rw [e, hlaw]
      have hsc : s * cosA s t ρ ≤ s := mul_le_of_le_one_right hs.le hc1.2
      have hm := mul_nonneg (sub_nonneg.2 hρs) (by linarith : 0 ≤ ρ + s - 2 * (s * cosA s t ρ))
      linarith
    have hnn : 0 ≤ 2 * s * Real.sin h := by positivity
    exact (sq_le_sq₀ hnn ht.le).1 hsq
  -- `β ≤ π/2 - α/2`
  have hsβ : Real.sin β ≤ Real.cos h := by
    have e : t * Real.sin β = s * (2 * Real.sin h * Real.cos h) := by rw [htsβ, hsin2]
    have : t * Real.sin β ≤ t * Real.cos h := by
      rw [e]
      calc s * (2 * Real.sin h * Real.cos h) = 2 * s * Real.sin h * Real.cos h := by ring
        _ ≤ t * Real.cos h := mul_le_mul_of_nonneg_right ht2 hcosh
    exact le_of_mul_le_mul_left this ht
  have hβle : β ≤ π / 2 - h := by
    by_contra hcon
    have hcon := not_le.1 hcon
    have := Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) hβpi2.le hcon
    rw [Real.sin_pi_div_two_sub] at this
    linarith
  -- assembly
  have htrig := lemA_trig hk hα0 hαpi
  rw [show α / 2 = h from rfl] at htrig
  have hA : t * k * (π + α) ≤ 2 * t * k * (π - β) := by
    have h' : π + α ≤ 2 * (π - β) := by linarith
    have := mul_le_mul_of_nonneg_left h' (mul_nonneg ht.le hk0)
    linarith
  have hB : 2 * s * Real.sin h * k * (π + α) ≤ t * k * (π + α) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht2 hk0) (by linarith)
  have hC : 2 * s * (α - Real.sin α) ≤ 2 * s * (k * Real.sin h * (π + α)) :=
    mul_le_mul_of_nonneg_left htrig (by linarith)
  have e : 2 * s * (k * Real.sin h * (π + α)) = 2 * s * Real.sin h * k * (π + α) := by ring
  rw [hS]
  linarith

/-! ### The derivative along `r ↦ (r, a + k r, r + u)` -/

set_option maxHeartbeats 1000000 in
/-- **`d/dr lensAc(r, a + kr, r + u)`** in the crossing regime: `2rα + 2tkβ - √P/ρ`. -/
theorem hasDerivAt_lensPath {a k u x : ℝ} (hx : 0 < x) (ht : 0 < a + k * x) (hρ : 0 < x + u)
    (h1 : |x - (a + k * x)| < x + u) (h2 : x + u < x + (a + k * x)) :
    HasDerivAt (fun y => lensAc y (a + k * y) (y + u))
      (2 * x * Real.arccos (cosA x (a + k * x) (x + u)) +
        2 * (a + k * x) * k * Real.arccos (cosA (a + k * x) x (x + u)) -
          √(Pq x (a + k * x) (x + u)) / (x + u)) x := by
  have hP := Pq_pos hx ht h1 h2
  have hsq1 := sqrt_one_sub_cosA (t := a + k * x) hx hρ
  have hsq2 := sqrt_one_sub_cosA (s := a + k * x) (t := x) ht hρ
  rw [Pq_comm] at hsq2
  have hS0 : 0 < √(Pq x (a + k * x) (x + u)) := Real.sqrt_pos.2 hP
  have hne : ∀ c : ℝ, 0 < √(1 - c ^ 2) → c ≠ -1 ∧ c ≠ 1 := by
    intro c hc
    have := Real.sqrt_pos.1 hc
    constructor <;> intro h <;> rw [h] at this <;> norm_num at this
  have hne1 := hne (cosA x (a + k * x) (x + u)) (by rw [hsq1]; positivity)
  have hne2 := hne (cosA (a + k * x) x (x + u)) (by rw [hsq2]; positivity)
  -- polynomial pieces
  have hN1 : HasDerivAt (fun y : ℝ => (y + u) ^ 2 + y ^ 2 - (a + k * y) ^ 2)
      (2 * (x + u) + 2 * x - 2 * (a + k * x) * k) x := by
    have e1 := ((hasDerivAt_id x).add_const u).pow 2
    have e2 := (hasDerivAt_id x).pow 2
    have e3 := (((hasDerivAt_id x).const_mul k).const_add a).pow 2
    exact ((e1.add e2).sub e3).congr_deriv (by simp only [id]; norm_num)
  have hD1 : HasDerivAt (fun y : ℝ => 2 * (y + u) * y) (2 * x + 2 * (x + u)) x := by
    have e := (((hasDerivAt_id x).add_const u).const_mul 2).mul (hasDerivAt_id x)
    exact e.congr_deriv (by simp only [id]; ring)
  have hN2 : HasDerivAt (fun y : ℝ => (y + u) ^ 2 + (a + k * y) ^ 2 - y ^ 2)
      (2 * (x + u) + 2 * (a + k * x) * k - 2 * x) x := by
    have e1 := ((hasDerivAt_id x).add_const u).pow 2
    have e2 := (hasDerivAt_id x).pow 2
    have e3 := (((hasDerivAt_id x).const_mul k).const_add a).pow 2
    exact ((e1.add e3).sub e2).congr_deriv (by simp only [id]; norm_num)
  have hD2 : HasDerivAt (fun y : ℝ => 2 * (y + u) * (a + k * y))
      (2 * (a + k * x) + 2 * (x + u) * k) x := by
    have e := (((hasDerivAt_id x).add_const u).const_mul 2).mul
      (((hasDerivAt_id x).const_mul k).const_add a)
    exact e.congr_deriv (by simp only [id]; ring)
  have hd1 : 2 * (x + u) * x ≠ 0 := by positivity
  have hd2 : 2 * (x + u) * (a + k * x) ≠ 0 := by positivity
  have hC1 : HasDerivAt (fun y : ℝ => cosA y (a + k * y) (y + u))
      (((2 * (x + u) + 2 * x - 2 * (a + k * x) * k) * (2 * (x + u) * x) -
        ((x + u) ^ 2 + x ^ 2 - (a + k * x) ^ 2) * (2 * x + 2 * (x + u))) /
          (2 * (x + u) * x) ^ 2) x := hN1.div hD1 hd1
  have hC2 : HasDerivAt (fun y : ℝ => cosA (a + k * y) y (y + u))
      (((2 * (x + u) + 2 * (a + k * x) * k - 2 * x) * (2 * (x + u) * (a + k * x)) -
        ((x + u) ^ 2 + (a + k * x) ^ 2 - x ^ 2) * (2 * (a + k * x) + 2 * (x + u) * k)) /
          (2 * (x + u) * (a + k * x)) ^ 2) x := hN2.div hD2 hd2
  have hA1 := HasDerivAt.comp (h := fun y : ℝ => cosA y (a + k * y) (y + u)) x
    (Real.hasDerivAt_arccos hne1.1 hne1.2) hC1
  have hA2 := HasDerivAt.comp (h := fun y : ℝ => cosA (a + k * y) y (y + u)) x
    (Real.hasDerivAt_arccos hne2.1 hne2.2) hC2
  -- the product `P`
  have f1 : HasDerivAt (fun y : ℝ => y + (a + k * y) - (y + u)) k x := by
    have e := ((hasDerivAt_id x).add (((hasDerivAt_id x).const_mul k).const_add a)).sub
      ((hasDerivAt_id x).add_const u)
    exact e.congr_deriv (by ring)
  have f2 : HasDerivAt (fun y : ℝ => y + u + y - (a + k * y)) (2 - k) x := by
    have e := (((hasDerivAt_id x).add_const u).add (hasDerivAt_id x)).sub
      (((hasDerivAt_id x).const_mul k).const_add a)
    exact e.congr_deriv (by ring)
  have f3 : HasDerivAt (fun y : ℝ => y + u - y + (a + k * y)) k x := by
    have e := (((hasDerivAt_id x).add_const u).sub (hasDerivAt_id x)).add
      (((hasDerivAt_id x).const_mul k).const_add a)
    exact e.congr_deriv (by ring)
  have f4 : HasDerivAt (fun y : ℝ => y + u + y + (a + k * y)) (2 + k) x := by
    have e := (((hasDerivAt_id x).add_const u).add (hasDerivAt_id x)).add
      (((hasDerivAt_id x).const_mul k).const_add a)
    exact e.congr_deriv (by ring)
  have hPd : HasDerivAt (fun y : ℝ => Pq y (a + k * y) (y + u))
      (((k * (x + u + x - (a + k * x)) + (x + (a + k * x) - (x + u)) * (2 - k)) *
        (x + u - x + (a + k * x)) + (x + (a + k * x) - (x + u)) * (x + u + x - (a + k * x)) * k) *
        (x + u + x + (a + k * x)) + (x + (a + k * x) - (x + u)) * (x + u + x - (a + k * x)) *
        (x + u - x + (a + k * x)) * (2 + k)) x := ((f1.mul f2).mul f3).mul f4
  have hPs := (hPd.sqrt (ne_of_gt hP)).div_const 2
  have hx2 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x :=
    (hasDerivAt_pow 2 x).congr_deriv (by norm_num)
  have ht2 : HasDerivAt (fun y : ℝ => (a + k * y) ^ 2) (2 * (a + k * x) * k) x := by
    have e := (((hasDerivAt_id x).const_mul k).const_add a).pow 2
    exact e.congr_deriv (by simp only [id]; norm_num)
  have hG := ((hx2.mul hA1).add (ht2.mul hA2)).sub hPs
  refine hG.congr_deriv ?_
  -- the algebra of the derivative
  simp only [Function.comp_apply]
  rw [hsq1, hsq2, one_div_div, one_div_div]
  have hSS : √(Pq x (a + k * x) (x + u)) ^ 2 = Pq x (a + k * x) (x + u) := Real.sq_sqrt hP.le
  have hxne : x ≠ 0 := hx.ne'
  have htne : a + k * x ≠ 0 := ht.ne'
  have hρne : x + u ≠ 0 := hρ.ne'
  have hSne : √(Pq x (a + k * x) (x + u)) ≠ 0 := hS0.ne'
  have key : 2 * (x + u) * x ^ 3 *
        (((2 * (x + u) + 2 * x - 2 * (a + k * x) * k) * (2 * (x + u) * x) -
          ((x + u) ^ 2 + x ^ 2 - (a + k * x) ^ 2) * (2 * x + 2 * (x + u))) /
            (2 * (x + u) * x) ^ 2) +
      2 * (x + u) * (a + k * x) ^ 3 *
        (((2 * (x + u) + 2 * (a + k * x) * k - 2 * x) * (2 * (x + u) * (a + k * x)) -
          ((x + u) ^ 2 + (a + k * x) ^ 2 - x ^ 2) * (2 * (a + k * x) + 2 * (x + u) * k)) /
            (2 * (x + u) * (a + k * x)) ^ 2) +
      (((k * (x + u + x - (a + k * x)) + (x + (a + k * x) - (x + u)) * (2 - k)) *
        (x + u - x + (a + k * x)) + (x + (a + k * x) - (x + u)) * (x + u + x - (a + k * x)) * k) *
        (x + u + x + (a + k * x)) + (x + (a + k * x) - (x + u)) * (x + u + x - (a + k * x)) *
        (x + u - x + (a + k * x)) * (2 + k)) / 4 = Pq x (a + k * x) (x + u) / (x + u) := by
    unfold Pq
    field_simp
    ring
  have e5 : Pq x (a + k * x) (x + u) / (x + u) / √(Pq x (a + k * x) (x + u)) =
      √(Pq x (a + k * x) (x + u)) / (x + u) := by
    set S := √(Pq x (a + k * x) (x + u))
    rw [← hSS]
    field_simp
  linear_combination (-1 / √(Pq x (a + k * x) (x + u))) * key - e5

end

end TSPConstantL2.Overlap
