/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivArc
import TSPConstantL2.Gap2Cert.TriUnivCoord

/-!
# G12 (iii), code 5: the partial derivatives in closed form

On circle `i` (`j = i + 1`, `k = i + 2`) with `uⱼ`, `uₖ` the unit vectors to the other centres and `Δ`
an angle with `cos Δ = uₖ·uⱼ`, `sin Δ = uₖ × uⱼ`, `|Δ| ≤ 2π`, the angle `ψ` measured from `uₖ` puts
the point `cᵢ + rᵢ e` into `Dⱼ` iff `γᵢⱼ ≤ cos(ψ - Δ)` and into `Dₖ` iff `γᵢₖ ≤ cos ψ`
(`mem_disc_iff`). **`gradT_eq_arc`**: the partial derivatives `gradT x i c` are
`rᵢ Σₘ arcV`, with `arcV` the length `L` (`c = 2`) or `2 sin(L/2) R(μ) uₖ` (`c = 0, 1`) of the three
intervals of `arc_integral`.
-/

open MeasureTheory Set Filter Topology intervalIntegral

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

open TSPCheckL2.Gap2.Tri (V9 nxt prv)

/-! ## Membership in a disc along a circle -/

/-- **The point `o + r e(φ)` lies in `B(c, R)` iff `γ ≤ u·e(φ)`** (`u = (c - o)/|c - o|`,
`γ = trGam |c - o| r R`). -/
theorem mem_disc_iff {o c : Pt} {r R : ℝ} (hr : 0 < r)
    (hD : 0 < √((c.1 - o.1) ^ 2 + (c.2 - o.2) ^ 2)) (hR : 0 ≤ R) (φ : ℝ) :
    rayPt o r φ ∈ cdisk c R ↔ trGam (√((c.1 - o.1) ^ 2 + (c.2 - o.2) ^ 2)) r R ≤
      (c.1 - o.1) / √((c.1 - o.1) ^ 2 + (c.2 - o.2) ^ 2) * Real.cos φ +
        (c.2 - o.2) / √((c.1 - o.1) ^ 2 + (c.2 - o.2) ^ 2) * Real.sin φ := by
  set D := √((c.1 - o.1) ^ 2 + (c.2 - o.2) ^ 2) with hDdef
  have hD2 : D ^ 2 = (c.1 - o.1) ^ 2 + (c.2 - o.2) ^ 2 := Real.sq_sqrt (by positivity)
  have key : ((c.1 - o.1) / D * Real.cos φ + (c.2 - o.2) / D * Real.sin φ) * (2 * D * r) =
      2 * r * ((c.1 - o.1) * Real.cos φ + (c.2 - o.2) * Real.sin φ) := by
    field_simp
  have hsc := Real.sin_sq_add_cos_sq φ
  show euclidDist (rayPt o r φ) c ≤ R ↔ _
  unfold euclidDist BHHBounds.sqDist rayPt
  rw [Real.sqrt_le_left hR, trGam, div_le_iff₀ (by positivity)]
  have hexp : (o.1 + r * Real.cos φ - c.1) ^ 2 + (o.2 + r * Real.sin φ - c.2) ^ 2 =
      r ^ 2 - 2 * r * ((c.1 - o.1) * Real.cos φ + (c.2 - o.2) * Real.sin φ) + D ^ 2 := by
    rw [hD2]; linear_combination r ^ 2 * hsc
  rw [hexp]
  constructor <;> intro h <;> linarith [key]

/-! ## The frame of `uₖ` -/

theorem exists_angle {u v : ℝ} (h : u ^ 2 + v ^ 2 = 1) : ∃ θ, Real.cos θ = u ∧ Real.sin θ = v := by
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v, sq_nonneg (u + 1)]
  have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v, sq_nonneg (u - 1)]
  have hs : √(1 - u ^ 2) = |v| := by
    rw [show 1 - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_or_gt 0 v with hv | hv
  · exact ⟨Real.arccos u, Real.cos_arccos hu1 hu2, by rw [Real.sin_arccos, hs, abs_of_nonneg hv]⟩
  · exact ⟨-Real.arccos u, by rw [Real.cos_neg, Real.cos_arccos hu1 hu2],
      by rw [Real.sin_neg, Real.sin_arccos, hs, abs_of_neg hv, neg_neg]⟩

theorem dot_rot {ujx ujy ukx uky θ ψ Δ : ℝ} (hθc : Real.cos θ = ukx) (hθs : Real.sin θ = uky)
    (hc : Real.cos Δ = ukx * ujx + uky * ujy) (hs : Real.sin Δ = ukx * ujy - uky * ujx) :
    ujx * Real.cos (θ + ψ) + ujy * Real.sin (θ + ψ) = Real.cos (ψ - Δ) := by
  rw [Real.cos_add, Real.sin_add, Real.cos_sub, hθc, hθs, hc, hs]; ring

theorem dot_self_rot {ukx uky θ ψ : ℝ} (hθc : Real.cos θ = ukx) (hθs : Real.sin θ = uky)
    (hu : ukx ^ 2 + uky ^ 2 = 1) :
    ukx * Real.cos (θ + ψ) + uky * Real.sin (θ + ψ) = Real.cos ψ := by
  rw [Real.cos_add, Real.sin_add, hθc, hθs]; linear_combination Real.cos ψ * hu

/-- The direction factor of coordinate `c` at the angle `ψ` from `u`. -/
def gDir (ux uy : ℝ) (c : Fin 3) (ψ : ℝ) : ℝ :=
  if c.val = 0 then ux * Real.cos ψ - uy * Real.sin ψ
  else if c.val = 1 then uy * Real.cos ψ + ux * Real.sin ψ else 1

theorem continuous_gDir (ux uy : ℝ) (c : Fin 3) : Continuous (gDir ux uy c) := by
  unfold gDir; split_ifs <;> fun_prop

theorem rayP_eV_rot {ukx uky θ ψ : ℝ} (hθc : Real.cos θ = ukx) (hθs : Real.sin θ = uky) (c : Fin 3) :
    rayP (eV c) (θ + ψ) + eR c = gDir ukx uky c ψ := by
  unfold rayP eV eR gDir
  rw [Real.cos_add, Real.sin_add, hθc, hθs]
  fin_cases c <;> simp <;> ring

/-! ## The closed forms -/

/-- The length `max(lo, hi) - lo` of the interval `m`. -/
def arcL (Δ a b : ℝ) (m : ℤ) : ℝ := max (arcLo Δ a b m) (arcHi Δ a b m) - arcLo Δ a b m

/-- The midpoint of the interval `m`. -/
def arcMu (Δ a b : ℝ) (m : ℤ) : ℝ := (arcLo Δ a b m + max (arcLo Δ a b m) (arcHi Δ a b m)) / 2

/-- `∫ gDir` over the interval `m`: `2 sin(L/2) R(μ) u` (`c = 0, 1`) or `L` (`c = 2`). -/
def arcV (Δ a b ux uy : ℝ) (c : Fin 3) (m : ℤ) : ℝ :=
  if c.val = 0 then
    2 * Real.sin (arcL Δ a b m / 2) * (ux * Real.cos (arcMu Δ a b m) - uy * Real.sin (arcMu Δ a b m))
  else if c.val = 1 then
    2 * Real.sin (arcL Δ a b m / 2) * (uy * Real.cos (arcMu Δ a b m) + ux * Real.sin (arcMu Δ a b m))
  else arcL Δ a b m

theorem integral_gDir (Δ a b ux uy : ℝ) (c : Fin 3) (m : ℤ) :
    ∫ ψ in (arcLo Δ a b m)..(max (arcLo Δ a b m) (arcHi Δ a b m)), gDir ux uy c ψ =
      arcV Δ a b ux uy c m := by
  have hL : arcL Δ a b m = max (arcLo Δ a b m) (arcHi Δ a b m) - arcLo Δ a b m := rfl
  have hM : arcMu Δ a b m = (arcLo Δ a b m + max (arcLo Δ a b m) (arcHi Δ a b m)) / 2 := rfl
  set l := arcLo Δ a b m
  set h := max (arcLo Δ a b m) (arcHi Δ a b m)
  have ic : ∀ u : ℝ, IntervalIntegrable (fun ψ => u * Real.cos ψ) volume l h :=
    fun u => (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have is : ∀ u : ℝ, IntervalIntegrable (fun ψ => u * Real.sin ψ) volume l h :=
    fun u => (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have e1 : Real.sin h - Real.sin l = 2 * Real.sin ((h - l) / 2) * Real.cos ((l + h) / 2) := by
    rw [Real.sin_sub_sin, add_comm h l]
  have e2 : Real.cos l - Real.cos h = 2 * Real.sin ((h - l) / 2) * Real.sin ((l + h) / 2) := by
    rw [Real.cos_sub_cos, show (l - h) / 2 = -((h - l) / 2) by ring, Real.sin_neg]; ring
  unfold gDir arcV
  rw [hL, hM]
  fin_cases c
  · simp only [Fin.isValue, Fin.val_zero, if_true]
    rw [intervalIntegral.integral_sub (ic ux) (is uy), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin, e1, e2]
    ring
  · simp only [Fin.isValue, Fin.val_one, one_ne_zero, if_false, if_true]
    rw [intervalIntegral.integral_add (ic uy) (is ux), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_cos, integral_sin, e1, e2]
    ring
  · simp only [Fin.isValue, Fin.reduceFinMk, Fin.val_two, OfNat.ofNat_ne_zero, if_false,
      show (2 : ℕ) ≠ 1 by decide]
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]

/-! ## The partial derivatives -/

/-- `(cⱼ - cᵢ)ₓ / |cⱼ - cᵢ|`. -/
def uX (x : V9 ℝ) (i j : Fin 3) : ℝ := (x.cx j - x.cx i) / cdist x i j

/-- `(cⱼ - cᵢ)_y / |cⱼ - cᵢ|`. -/
def uY (x : V9 ℝ) (i j : Fin 3) : ℝ := (x.cy j - x.cy i) / cdist x i j

/-- `γᵢⱼ`. -/
def gamT (x : V9 ℝ) (i j : Fin 3) : ℝ := trGam (cdist x i j) (x.rr i) (x.rr j)

theorem uX_sq_add (x : V9 ℝ) (i j : Fin 3) (hd : 0 < cdist x i j) :
    uX x i j ^ 2 + uY x i j ^ 2 = 1 := by
  unfold uX uY
  have h2 : cdist x i j ^ 2 = (x.cx j - x.cx i) ^ 2 + (x.cy j - x.cy i) ^ 2 :=
    Real.sq_sqrt (by positivity)
  field_simp
  linarith

theorem mem_disc_csOf (x : V9 ℝ) (i j : Fin 3) (hr : 0 < x.rr i) (hd : 0 < cdist x i j)
    (hrj : 0 ≤ x.rr j) (φ : ℝ) :
    rayPt (csOf x i) (x.rr i) φ ∈ cdisk (csOf x j) (x.rr j) ↔
      gamT x i j ≤ uX x i j * Real.cos φ + uY x i j * Real.sin φ :=
  mem_disc_iff (o := csOf x i) (c := csOf x j) hr hd hrj φ

/-- **The partial derivatives of the area in closed form** (`rᵢ > 0`, both other centres at a
positive distance, `rⱼ, rₖ ≥ 0`, `Δ` the angle from `uₖ` to `uⱼ` with `|Δ| ≤ 2π`). -/
theorem gradT_eq_arc (x : V9 ℝ) (i c : Fin 3) (hr : 0 < x.rr i)
    (hdj : 0 < cdist x i (nxt i)) (hdk : 0 < cdist x i (prv i))
    (hrj : 0 ≤ x.rr (nxt i)) (hrk : 0 ≤ x.rr (prv i)) {Δ : ℝ} (hΔ : |Δ| ≤ 2 * Real.pi)
    (hc : Real.cos Δ = uX x i (prv i) * uX x i (nxt i) + uY x i (prv i) * uY x i (nxt i))
    (hs : Real.sin Δ = uX x i (prv i) * uY x i (nxt i) - uY x i (prv i) * uX x i (nxt i)) :
    gradT x i c = x.rr i *
      (arcV Δ (Real.arccos (gamT x i (nxt i))) (Real.arccos (gamT x i (prv i)))
          (uX x i (prv i)) (uY x i (prv i)) c (-1) +
        arcV Δ (Real.arccos (gamT x i (nxt i))) (Real.arccos (gamT x i (prv i)))
          (uX x i (prv i)) (uY x i (prv i)) c 0 +
        arcV Δ (Real.arccos (gamT x i (nxt i))) (Real.arccos (gamT x i (prv i)))
          (uX x i (prv i)) (uY x i (prv i)) c 1) := by
  have hp := Real.pi_pos
  obtain ⟨θ, hθc, hθs⟩ := exists_angle (uX_sq_add x i (prv i) hdk)
  set F : ℝ → ℝ := fun φ => (Kof x i).indicator 1 (rayPt (csOf x i) (x.rr i) φ) * x.rr i *
    (rayP (eV c) φ + eR c) with hF
  have hper : Function.Periodic F (2 * Real.pi) := by
    intro φ
    simp only [hF, rayPt, rayP, Real.cos_add_two_pi, Real.sin_add_two_pi]
  have hpt : ∀ ψ, F (θ + ψ) = x.rr i *
      arcInt (gamT x i (nxt i)) (gamT x i (prv i)) Δ (gDir (uX x i (prv i)) (uY x i (prv i)) c) ψ := by
    intro ψ
    have hj := mem_disc_csOf x i (nxt i) hr hdj hrj (θ + ψ)
    have hk := mem_disc_csOf x i (prv i) hr hdk hrk (θ + ψ)
    rw [dot_rot hθc hθs hc hs] at hj
    rw [dot_self_rot hθc hθs (uX_sq_add x i (prv i) hdk)] at hk
    simp only [hF, rayP_eV_rot hθc hθs c, arcInt, Kof]
    by_cases h : rayPt (csOf x i) (x.rr i) (θ + ψ) ∈
        cdisk (csOf x (nxt i)) (x.rr (nxt i)) ∩ cdisk (csOf x (prv i)) (x.rr (prv i))
    · rw [indicator_of_mem h, if_pos ⟨hj.mp h.1, hk.mp h.2⟩, Pi.one_apply]; ring
    · rw [indicator_of_notMem h, if_neg fun h' => h ⟨hj.mpr h'.1, hk.mpr h'.2⟩]; ring
  have h1 : gradT x i c = ∫ φ in (-Real.pi)..Real.pi, F φ := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
    rfl
  have h2 : ∫ φ in (-Real.pi)..Real.pi, F φ = ∫ ψ in (-Real.pi)..Real.pi, F (θ + ψ) := by
    rw [intervalIntegral.integral_comp_add_left F θ]
    have := hper.intervalIntegral_add_eq (θ + -Real.pi) (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show θ + -Real.pi + 2 * Real.pi = θ + Real.pi by ring] at this
    exact this.symm
  rw [h1, h2]
  simp only [hpt]
  rw [intervalIntegral.integral_const_mul, arc_integral (continuous_gDir _ _ c) hΔ,
    integral_gDir, integral_gDir, integral_gDir]

end T3

end Gap2

end

end TSPConstantL2
