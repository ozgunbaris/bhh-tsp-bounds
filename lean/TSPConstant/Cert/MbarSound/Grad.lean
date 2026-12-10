/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Limit.Degree

/-!
# Lemma 8.31: the gradient bound for `θ`

Helper module of WP-N8 (written by WP-N8b) for `TSPConstant.MCells_of_ranges`: Lemma 8.31
(`lem:Mgrad`, paper:2308-2326) as `mgrad`, with the Euclidean length `nrm` and the unit vector
`unitV` of a vector of the plane. The proof replaces the paper's integration of the gradient along
a segment by two supporting lines: `|ξ_i - ξ_j| ≥ ⟨ξ_i - ξ_j, u⟩` and `|ξ_i| = ⟨ξ_i, w⟩` for the
unit vectors `u` of `a_i - ξ_j` and `w` of `ξ_i`, so that the change of `|ξ_i - ξ_j| - |ξ_i|` is at
least `-δ_i |u - w|`; `unitV_close` bounds `|u - w|` as the paper bounds the gradient.
-/

open BHHBounds (Pt euclidDist sqDist)

namespace TSPConstant

namespace WP_N8b

noncomputable section

/-- The Euclidean length of a vector. -/
def nrm (v : Pt) : ℝ := Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

/-- The unit vector `v / |v|`. -/
def unitV (v : Pt) : Pt := (v.1 / nrm v, v.2 / nrm v)

theorem nrm_nonneg (v : Pt) : 0 ≤ nrm v := Real.sqrt_nonneg _

theorem nrm_sq (v : Pt) : nrm v ^ 2 = v.1 ^ 2 + v.2 ^ 2 := Real.sq_sqrt (by positivity)

theorem euclidDist_eq_nrm (p q : Pt) : euclidDist p q = nrm (p - q) := by
  simp [euclidDist, sqDist, nrm]

theorem nrm_sub_comm (p q : Pt) : nrm (p - q) = nrm (q - p) := by
  rw [← euclidDist_eq_nrm, ← euclidDist_eq_nrm, BHHBounds.euclidDist_symm]

theorem nrm_add_le (u v : Pt) : nrm (u + v) ≤ nrm u + nrm v := by
  have h := BHHBounds.euclidDist_triangle (u + v) v 0
  rw [euclidDist_eq_nrm, euclidDist_eq_nrm, euclidDist_eq_nrm] at h
  simpa using h

/-- Cauchy and Schwarz in the plane. -/
theorem dot_le (u v : Pt) : u.1 * v.1 + u.2 * v.2 ≤ nrm u * nrm v := by
  have h : (u.1 * v.1 + u.2 * v.2) ^ 2 ≤ (nrm u * nrm v) ^ 2 := by
    rw [mul_pow, nrm_sq, nrm_sq]
    nlinarith [sq_nonneg (u.1 * v.2 - u.2 * v.1)]
  exact abs_le_of_sq_le_sq' h (mul_nonneg (nrm_nonneg _) (nrm_nonneg _)) |>.2

theorem neg_dot_le (u v : Pt) : -(u.1 * v.1 + u.2 * v.2) ≤ nrm u * nrm v := by
  have h := dot_le (-u) v
  have e : nrm (-u) = nrm u := by simp [nrm]
  rw [e] at h
  simp only [Prod.fst_neg, Prod.snd_neg] at h
  linarith

theorem nrm_unitV {v : Pt} (hv : 0 < nrm v) : nrm (unitV v) = 1 := by
  have h := nrm_sq v
  have e : (unitV v).1 ^ 2 + (unitV v).2 ^ 2 = 1 := by
    simp only [unitV, div_pow]
    rw [← add_div, ← h]
    exact div_self (by positivity)
  rw [nrm, e, Real.sqrt_one]

theorem dot_unitV {v : Pt} (hv : 0 < nrm v) : v.1 * (unitV v).1 + v.2 * (unitV v).2 = nrm v := by
  have h := nrm_sq v
  simp only [unitV]
  field_simp
  linarith [h]

/-- Unit vectors of nearby vectors are close: `|w - v| ≤ r < |v|` gives
`|w/|w| - v/|v|| ≤ √2 r / |v|` (proof of Lemma 8.31). -/
theorem unitV_close {v w : Pt} {r : ℝ} (hr : nrm (w - v) ≤ r) (hrv : r < nrm v) :
    nrm (unitV w - unitV v) ≤ Real.sqrt 2 * r / nrm v := by
  have hr0 : 0 ≤ r := (nrm_nonneg _).trans hr
  have hv : 0 < nrm v := lt_of_le_of_lt hr0 hrv
  have hwv : nrm v ≤ nrm w + nrm (v - w) := by
    have := nrm_add_le w (v - w)
    simpa using this
  have hw : 0 < nrm w := by rw [nrm_sub_comm] at hwv; linarith
  set nv := nrm v with hnv
  set nw := nrm w with hnw
  have hv2 := nrm_sq v
  have hw2 := nrm_sq w
  set P := w.1 * v.1 + w.2 * v.2 with hP
  have hPpos : nv * (nv - r) ≤ P := by
    have h1 := neg_dot_le (w - v) v
    simp only [Prod.fst_sub, Prod.snd_sub] at h1
    have h2 : nrm (w - v) * nv ≤ r * nv := mul_le_mul_of_nonneg_right hr hv.le
    nlinarith
  have hPle : P ≤ nw * nv := dot_le w v
  -- the cross product
  set X := w.1 * v.2 - w.2 * v.1 with hX
  have hlag : P ^ 2 + X ^ 2 = nw ^ 2 * nv ^ 2 := by rw [hw2, hv2]; ring
  have hX2 : X ^ 2 ≤ nw ^ 2 * r ^ 2 := by
    have e : X = w.1 * (v - w).2 - w.2 * (v - w).1 := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    have h1 : X ^ 2 ≤ nw ^ 2 * nrm (v - w) ^ 2 := by
      rw [e, hw2, nrm_sq]
      nlinarith [sq_nonneg (w.1 * (v - w).1 + w.2 * (v - w).2)]
    have h2 : nrm (v - w) ^ 2 ≤ r ^ 2 := by
      rw [nrm_sub_comm]
      exact pow_le_pow_left₀ (nrm_nonneg _) hr 2
    nlinarith [sq_nonneg nw]
  have hsq : nrm (unitV w - unitV v) ^ 2 = 2 - 2 * P / (nw * nv) := by
    rw [nrm_sq]
    simp only [unitV, Prod.fst_sub, Prod.snd_sub]
    rw [← hnv, ← hnw]
    have e1 : (w.1 / nw - v.1 / nv) ^ 2 + (w.2 / nw - v.2 / nv) ^ 2 =
        (w.1 ^ 2 + w.2 ^ 2) / nw ^ 2 + (v.1 ^ 2 + v.2 ^ 2) / nv ^ 2 - 2 * P / (nw * nv) := by
      rw [hP]
      field_simp
      ring
    rw [e1, ← hw2, ← hv2, div_self (by positivity), div_self (by positivity)]
    ring
  have hkey : 2 - 2 * P / (nw * nv) ≤ (Real.sqrt 2 * r / nv) ^ 2 := by
    have hnn : 0 < nw * nv := mul_pos hw hv
    have hP0 : 0 ≤ P := le_trans (mul_nonneg hv.le (by linarith)) hPpos
    have h3 : (nw * nv - P) * (nw * nv) ≤ X ^ 2 := by nlinarith
    have h4 : (nw * nv - P) * nv ≤ nw * r ^ 2 := by
      have : nw * ((nw * nv - P) * nv) ≤ nw * (nw * r ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this hw
    have e : (Real.sqrt 2 * r / nv) ^ 2 = 2 * r ^ 2 / nv ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [e, show 2 - 2 * P / (nw * nv) = 2 * (nw * nv - P) / (nw * nv) by field_simp]
    rw [div_le_div_iff₀ hnn (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h4 hv.le]
  calc nrm (unitV w - unitV v) = Real.sqrt (nrm (unitV w - unitV v) ^ 2) :=
        (Real.sqrt_sq (nrm_nonneg _)).symm
    _ ≤ Real.sqrt ((Real.sqrt 2 * r / nv) ^ 2) := Real.sqrt_le_sqrt (hsq ▸ hkey)
    _ = Real.sqrt 2 * r / nv := Real.sqrt_sq (by positivity)

theorem nrm_neg (v : Pt) : nrm (-v) = nrm v := by simp [nrm]

/-- **Lemma 8.31** (`lem:Mgrad`, paper:2308-2326): with `δ_j ≥ 0`, `δ_i < |a_i|`,
`δ_i + δ_j < |a_i - a_j|`, `|ξ_i - a_i| ≤ δ_i` and `|ξ_j - a_j| ≤ δ_j`,
`|ξ_i - ξ_j| - |ξ_i| ≥ |a_i - a_j| - |a_i| - δ_j - δ_i min{χ_ij, 2}`. The proof uses the two
supporting lines `|ξ_i - ξ_j| ≥ ⟨ξ_i - ξ_j, u⟩` and `|ξ_i| = ⟨ξ_i, w⟩` with the unit vectors `u` of
`a_i - ξ_j` and `w` of `ξ_i`, and bounds `|u - w|` by `unitV_close`. -/
theorem mgrad {ai aj xi xj : Pt} {di dj : ℝ} (hdj : 0 ≤ dj) (hdi : di < nrm ai)
    (hdd : di + dj < nrm (ai - aj)) (hxi : nrm (xi - ai) ≤ di) (hxj : nrm (xj - aj) ≤ dj) :
    nrm (ai - aj) - nrm ai - dj - di * min (nrm (unitV (ai - aj) - unitV ai) +
      Real.sqrt 2 * ((di + dj) / nrm (ai - aj) + di / nrm ai)) 2 ≤ nrm (xi - xj) - nrm xi := by
  have hdi0 : 0 ≤ di := (nrm_nonneg _).trans hxi
  -- distances
  have hE : nrm (ai - aj) ≤ nrm (ai - xj) + nrm (xj - aj) := by
    have := nrm_add_le (ai - xj) (xj - aj)
    simpa using this
  have hax : 0 < nrm (ai - xj) := by linarith
  have hxi0 : 0 < nrm xi := by
    have := nrm_add_le xi (ai - xi)
    simp only [add_sub_cancel] at this
    rw [nrm_sub_comm] at this
    linarith
  set u := unitV (ai - xj) with hu
  set w := unitV xi with hw
  -- the two supporting lines
  have hA : nrm (ai - xj) + ((xi - ai).1 * u.1 + (xi - ai).2 * u.2) ≤ nrm (xi - xj) := by
    have h1 := dot_le (xi - xj) u
    rw [nrm_unitV hax, mul_one] at h1
    have h2 := dot_unitV hax
    rw [← hu] at h2
    simp only [Prod.fst_sub, Prod.snd_sub] at h1 h2 ⊢
    linarith
  have hB : nrm xi ≤ nrm ai + ((xi - ai).1 * w.1 + (xi - ai).2 * w.2) := by
    have h1 := dot_le ai w
    rw [nrm_unitV hxi0, mul_one] at h1
    have h2 := dot_unitV hxi0
    rw [← hw] at h2
    simp only [Prod.fst_sub, Prod.snd_sub]
    linarith
  have hC : -(di * nrm (u - w)) ≤ ((xi - ai).1 * u.1 + (xi - ai).2 * u.2) -
      ((xi - ai).1 * w.1 + (xi - ai).2 * w.2) := by
    have h1 := neg_dot_le (xi - ai) (u - w)
    have h2 : nrm (xi - ai) * nrm (u - w) ≤ di * nrm (u - w) :=
      mul_le_mul_of_nonneg_right hxi (nrm_nonneg _)
    have e : (xi - ai).1 * (u - w).1 + (xi - ai).2 * (u - w).2 =
        ((xi - ai).1 * u.1 + (xi - ai).2 * u.2) - ((xi - ai).1 * w.1 + (xi - ai).2 * w.2) := by
      simp only [Prod.fst_sub, Prod.snd_sub]
      ring
    linarith
  -- the length of `u - w`
  have hD2 : nrm (u - w) ≤ 2 := by
    have h1 := nrm_add_le u (-w)
    rw [nrm_neg, nrm_unitV hax, nrm_unitV hxi0, ← sub_eq_add_neg] at h1
    linarith
  have hD1 : nrm (u - w) ≤ nrm (unitV (ai - aj) - unitV ai) +
      Real.sqrt 2 * ((di + dj) / nrm (ai - aj) + di / nrm ai) := by
    have h1 : nrm (u - unitV (ai - aj)) ≤ Real.sqrt 2 * dj / nrm (ai - aj) := by
      refine unitV_close ?_ (by linarith)
      rw [show ai - xj - (ai - aj) = -(xj - aj) by abel, nrm_neg]
      exact hxj
    have h2 : nrm (unitV ai - w) ≤ Real.sqrt 2 * di / nrm ai := by
      rw [nrm_sub_comm]
      exact unitV_close hxi hdi
    have h3 : nrm (u - w) ≤ nrm (u - unitV (ai - aj)) + nrm (unitV (ai - aj) - unitV ai) +
        nrm (unitV ai - w) := by
      have e : u - w = (u - unitV (ai - aj)) + (unitV (ai - aj) - unitV ai) + (unitV ai - w) := by
        abel
      have h5 := nrm_add_le (u - unitV (ai - aj) + (unitV (ai - aj) - unitV ai)) (unitV ai - w)
      have h6 := nrm_add_le (u - unitV (ai - aj)) (unitV (ai - aj) - unitV ai)
      rw [e]
      linarith
    have hpos : 0 < nrm (ai - aj) := by linarith
    have hdd' : dj ≤ di + dj := by linarith
    have h4 : Real.sqrt 2 * dj / nrm (ai - aj) ≤ Real.sqrt 2 * (di + dj) / nrm (ai - aj) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdd' (Real.sqrt_nonneg 2))
        hpos.le
    have e2 : Real.sqrt 2 * ((di + dj) / nrm (ai - aj) + di / nrm ai) =
        Real.sqrt 2 * (di + dj) / nrm (ai - aj) + Real.sqrt 2 * di / nrm ai := by ring
    rw [e2]
    linarith
  have hD : di * nrm (u - w) ≤ di * min (nrm (unitV (ai - aj) - unitV ai) +
      Real.sqrt 2 * ((di + dj) / nrm (ai - aj) + di / nrm ai)) 2 :=
    mul_le_mul_of_nonneg_left (le_min hD1 hD2) hdi0
  linarith

end

end WP_N8b

end TSPConstant
