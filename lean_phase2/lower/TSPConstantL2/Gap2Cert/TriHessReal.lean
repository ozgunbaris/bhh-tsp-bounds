/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriGradCert

/-!
# G12 (iii): real calculus for the Hessian of the three-disc area

* `pvx`, `pvy`: the crossing point of circles `i`, `j` seen from `cᵢ` (`aᵢⱼ u - σ h u⊥` form);
* `dvR`, `dlin`: the derivative of its polar angle about `cᵢ` (`vertexDalpha` in reals);
* **`hasDerivAt_pv`**: along a curve, `(X - cᵢ)' = (rᵢ'/rᵢ)(X - cᵢ) + α' J(X - cᵢ)` with `α' = dlin`.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 crPair vPartner vSign)

/-! ## The vertex and the derivative of its angle -/

/-- `(X - cᵢ)ₓ = aᵢⱼ uₓ - σ h u_y` for the crossing point `X` of circles `i`, `j` on side `σ`. -/
def pvx (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : ℝ :=
  trA (cdist X i j) (X.rr i) (X.rr j) * ((X.cx j - X.cx i) / cdist X i j) -
    σ * trH (cdist X i j) (X.rr i) (X.rr j) * ((X.cy j - X.cy i) / cdist X i j)

/-- `(X - cᵢ)_y = aᵢⱼ u_y + σ h uₓ`. -/
def pvy (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : ℝ :=
  trA (cdist X i j) (X.rr i) (X.rr j) * ((X.cy j - X.cy i) / cdist X i j) +
    σ * trH (cdist X i j) (X.rr i) (X.rr j) * ((X.cx j - X.cx i) / cdist X i j)

/-- `∂α/∂cⱼₓ` (`ax` of `vertexDalpha`). -/
def dAx (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : ℝ :=
  -((X.cy j - X.cy i) / cdist X i j) * (1 / cdist X i j) -
    σ * (trA (cdist X j i) (X.rr j) (X.rr i) / (cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j))) *
      ((X.cx j - X.cx i) / cdist X i j)

/-- `∂α/∂cⱼ_y` (`ay`). -/
def dAy (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : ℝ :=
  (X.cx j - X.cx i) / cdist X i j * (1 / cdist X i j) -
    σ * (trA (cdist X j i) (X.rr j) (X.rr i) / (cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j))) *
      ((X.cy j - X.cy i) / cdist X i j)

/-- `∂α/∂rⱼ` (`vj`). -/
def dVj (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : ℝ :=
  σ * (X.rr j / (cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j)))

/-- `∂α/∂rᵢ` (`vi`). -/
def dVi (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : ℝ :=
  -σ * ((X.rr i ^ 2 + X.rr j ^ 2 - cdist X i j ^ 2) /
    (2 * (cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j) * X.rr i)))

/-- The gradient of the polar angle of the vertex about `cᵢ` (the vector `D` of `vertexDalpha`). -/
def dvR (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) : V9 ℝ :=
  V9.ofFn fun i' c =>
    if i' = j then (if c.val = 0 then dAx X i j σ else if c.val = 1 then dAy X i j σ else dVj X i j σ)
    else if i' = i then
      (if c.val = 0 then -dAx X i j σ else if c.val = 1 then -dAy X i j σ else dVi X i j σ)
    else 0

/-- The derivative of the polar angle along the velocity `V`. -/
def dlin (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) (V : V9 ℝ) : ℝ :=
  dAx X i j σ * (V.cx j - V.cx i) + dAy X i j σ * (V.cy j - V.cy i) + dVj X i j σ * V.rr j +
    dVi X i j σ * V.rr i

theorem dvR_dot (X V : V9 ℝ) {i j : Fin 3} (hij : i ≠ j) (σ : ℝ) :
    ∑ i', ∑ c, (dvR X i j σ).ent i' c * V.ent i' c = dlin X i j σ V := by
  unfold dlin dvR
  simp only [ent_ofFn, Fin.sum_univ_three, V9.cx, V9.cy, V9.rr]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> ring

/-! ## The algebra -/

/-- The second circle relation is met by the claimed derivative. -/
theorem vert_alg {d a h ux uy s ri rj wx1 wy1 ri1 rj1 Dl rho : ℝ} (hd : d ≠ 0) (hh0 : h ≠ 0)
    (hr0 : ri ≠ 0) (hu : ux ^ 2 + uy ^ 2 = 1) (hh : a ^ 2 + h ^ 2 = ri ^ 2)
    (ha : 2 * d * a = d ^ 2 + ri ^ 2 - rj ^ 2) (hs : s ^ 2 = 1)
    (hD : 2 * d * h * ri * Dl = 2 * ri * h * (-uy * wx1 + ux * wy1) -
      2 * s * ri * (d - a) * (ux * wx1 + uy * wy1) + 2 * s * ri * rj * rj1 -
      s * (ri ^ 2 + rj ^ 2 - d ^ 2) * ri1)
    (hρ : ri * rho = ri1) :
    (a * ux - s * h * uy - d * ux) * (rho * (a * ux - s * h * uy) - (a * uy + s * h * ux) * Dl - wx1) +
      (a * uy + s * h * ux - d * uy) * (rho * (a * uy + s * h * ux) + (a * ux - s * h * uy) * Dl - wy1) =
      rj * rj1 := by
  have key : 2 * d * h * ri * ((a * ux - s * h * uy - d * ux) *
      (rho * (a * ux - s * h * uy) - (a * uy + s * h * ux) * Dl - wx1) +
      (a * uy + s * h * ux - d * uy) * (rho * (a * uy + s * h * ux) + (a * ux - s * h * uy) * Dl - wy1)) =
      2 * d * h * ri * (rj * rj1) := by
    linear_combination (2*a*d*h*ri*ux^3*wx1 + 2*a*d*h*ri*ux^2*uy*wy1 + 2*a*d*h*ri*ux*uy^2*wx1 + 2*a*d*h*ri*uy^3*wy1 + d^3*h*ri1*ux^2 + d^3*h*ri1*uy^2 - 2*d^2*h*ri*ux^3*wx1 - 2*d^2*h*ri*ux^2*uy*wy1 - 2*d^2*h*ri*ux*uy^2*wx1 - 2*d^2*h*ri*uy^3*wy1 + 2*d*h^3*ri1*ux^2 + 2*d*h^3*ri1*uy^2 - d*h*ri^2*ri1*ux^2 - d*h*ri^2*ri1*uy^2 + 2*d*h*ri*rj*rj1*ux^2 + 2*d*h*ri*rj*rj1*uy^2 - d*h*ri1*rj^2*ux^2 - d*h*ri1*rj^2*uy^2) * hs + (2*d*h*ri1*ux^2 + 2*d*h*ri1*uy^2) * hh + (-2*a*d^2*h*ri1 + 2*a*d*h*ri*ux*wx1 + 2*a*d*h*ri*uy*wy1 + d^3*h*ri1 - 2*d^2*h*ri*ux*wx1 - 2*d^2*h*ri*uy*wy1 + 2*d*h^2*ri*s*ux*wy1 - 2*d*h^2*ri*s*uy*wx1 + d*h*ri^2*ri1 + 2*d*h*ri*rj*rj1 - d*h*ri1*rj^2) * hu + (-d*h*ri1) * ha + (d*h*s*ux^2 + d*h*s*uy^2) * hD + (2*a^2*d*h*ux^2 + 2*a^2*d*h*uy^2 - 2*a*d^2*h*ux^2 - 2*a*d^2*h*uy^2 + 2*d*h^3*s^2*ux^2 + 2*d*h^3*s^2*uy^2) * hρ
  have hM : 2 * d * h * ri ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hd) hh0) hr0
  exact mul_left_cancel₀ hM key

/-- The vertex lies on both circles. -/
theorem pv_circ {X : V9 ℝ} {i j : Fin 3} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hc : Cross (cdist X i j) (X.rr i) (X.rr j)) :
    pvx X i j σ ^ 2 + pvy X i j σ ^ 2 = X.rr i ^ 2 ∧
      (pvx X i j σ - (X.cx j - X.cx i)) ^ 2 + (pvy X i j σ - (X.cy j - X.cy i)) ^ 2 = X.rr j ^ 2 := by
  have hd := hc.1
  have hd2 : cdist X i j ^ 2 = (X.cx j - X.cx i) ^ 2 + (X.cy j - X.cy i) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hh : trH (cdist X i j) (X.rr i) (X.rr j) ^ 2 =
      X.rr i ^ 2 - trA (cdist X i j) (X.rr i) (X.rr j) ^ 2 := trH_sq hc
  have ha : 2 * cdist X i j * trA (cdist X i j) (X.rr i) (X.rr j) =
      cdist X i j ^ 2 + X.rr i ^ 2 - X.rr j ^ 2 := by
    unfold trA; field_simp
  have hu : ((X.cx j - X.cx i) / cdist X i j) ^ 2 + ((X.cy j - X.cy i) / cdist X i j) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hd2]; exact div_self (by positivity)
  have ewx : X.cx j - X.cx i = cdist X i j * ((X.cx j - X.cx i) / cdist X i j) := by field_simp
  have ewy : X.cy j - X.cy i = cdist X i j * ((X.cy j - X.cy i) / cdist X i j) := by field_simp
  unfold pvx pvy
  generalize (X.cx j - X.cx i) / cdist X i j = ux at hu ewx ⊢
  generalize (X.cy j - X.cy i) / cdist X i j = uy at hu ewy ⊢
  rw [ewx, ewy]
  generalize trA (cdist X i j) (X.rr i) (X.rr j) = a at *
  generalize trH (cdist X i j) (X.rr i) (X.rr j) = h at *
  generalize cdist X i j = d at *
  constructor
  · linear_combination (a ^ 2 + σ ^ 2 * h ^ 2) * hu + h ^ 2 * hσ + hh
  · linear_combination ((a - d) ^ 2 + σ ^ 2 * h ^ 2) * hu + h ^ 2 * hσ + hh - ha

/-! ## The derivative of the vertex along a curve -/

/-- The vertex is differentiable along a curve on which the pair keeps crossing. -/
theorem differentiableAt_pv {f : ℝ → V9 ℝ} {τ : ℝ}
    (hdd : ∀ i c, DifferentiableAt ℝ (fun y => (f y).ent i c) τ) {i j : Fin 3} (σ : ℝ)
    (hcr : ∀ᶠ y in 𝓝 τ, Cross (cdist (f y) i j) ((f y).rr i) ((f y).rr j)) :
    DifferentiableAt ℝ (fun y => pvx (f y) i j σ) τ ∧
      DifferentiableAt ℝ (fun y => pvy (f y) i j σ) τ := by
  have hc0 := hcr.self_of_nhds
  set S : ℝ → ℝ := fun y => ((f y).ent j 0 - (f y).ent i 0) ^ 2 + ((f y).ent j 1 - (f y).ent i 1) ^ 2
  have hS : DifferentiableAt ℝ S τ :=
    ((((hdd j 0).sub (hdd i 0)).pow 2).add (((hdd j 1).sub (hdd i 1)).pow 2))
  have hDpos : 0 < √(S τ) := hc0.1
  have hS0 : S τ ≠ 0 := by
    intro h0; rw [h0, Real.sqrt_zero] at hDpos; exact lt_irrefl 0 hDpos
  have hD : DifferentiableAt ℝ (fun y => √(S y)) τ := hS.sqrt hS0
  have hri := hdd i 2
  have hrj := hdd j 2
  have hA : DifferentiableAt ℝ (fun y => trA (√(S y)) ((f y).ent i 2) ((f y).ent j 2)) τ := by
    unfold trA
    exact (((hD.pow 2).add (hri.pow 2)).sub (hrj.pow 2)).div (hD.const_mul 2) (by positivity)
  have hQ : DifferentiableAt ℝ (fun y => trQ (√(S y)) ((f y).ent i 2) ((f y).ent j 2)) τ := by
    unfold trQ
    exact (((hD.pow 2).const_mul 4).mul (hri.pow 2)).sub
      ((((hD.pow 2).add (hri.pow 2)).sub (hrj.pow 2)).pow 2)
  have hQ0 : trQ (√(S τ)) ((f τ).ent i 2) ((f τ).ent j 2) ≠ 0 := by
    have := trK_pos hc0
    rw [trK_eq hc0] at this
    exact this.ne'
  have hH : DifferentiableAt ℝ (fun y => √(trQ (√(S y)) ((f y).ent i 2) ((f y).ent j 2)) /
      (2 * √(S y))) τ := (hQ.sqrt hQ0).div (hD.const_mul 2) (by positivity)
  have hHeq : (fun y => trH (cdist (f y) i j) ((f y).rr i) ((f y).rr j)) =ᶠ[𝓝 τ]
      fun y => √(trQ (√(S y)) ((f y).ent i 2) ((f y).ent j 2)) / (2 * √(S y)) :=
    hcr.mono fun y hy => trH_eq_sqrt hy
  have hux : DifferentiableAt ℝ (fun y => ((f y).ent j 0 - (f y).ent i 0) / √(S y)) τ :=
    ((hdd j 0).sub (hdd i 0)).div hD hDpos.ne'
  have huy : DifferentiableAt ℝ (fun y => ((f y).ent j 1 - (f y).ent i 1) / √(S y)) τ :=
    ((hdd j 1).sub (hdd i 1)).div hD hDpos.ne'
  have hH' : DifferentiableAt ℝ (fun y => trH (cdist (f y) i j) ((f y).rr i) ((f y).rr j)) τ :=
    hHeq.differentiableAt_iff.mpr hH
  exact ⟨(hA.mul hux).sub ((hH'.const_mul σ).mul huy), (hA.mul huy).add ((hH'.const_mul σ).mul hux)⟩

/-- A function that vanishes near `τ` has derivative `0` there. -/
theorem deriv_zero_of_eventually {F : ℝ → ℝ} {F' τ : ℝ} (h : HasDerivAt F F' τ)
    (h0 : ∀ᶠ y in 𝓝 τ, F y = 0) : F' = 0 :=
  h.unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq (h0.mono fun y hy => hy))

/-- **The derivative of the vertex along a curve**: `(X - cᵢ)' = (rᵢ'/rᵢ)(X - cᵢ) + α' J(X - cᵢ)`
with `α' = dlin`. -/
theorem hasDerivAt_pv {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ}
    (hd : ∀ i c, HasDerivAt (fun y => (f y).ent i c) (v.ent i c) τ) {i j : Fin 3} {σ : ℝ}
    (hσ : σ ^ 2 = 1) (hcr : ∀ᶠ y in 𝓝 τ, Cross (cdist (f y) i j) ((f y).rr i) ((f y).rr j)) :
    HasDerivAt (fun y => pvx (f y) i j σ)
        (v.rr i / (f τ).rr i * pvx (f τ) i j σ - pvy (f τ) i j σ * dlin (f τ) i j σ v) τ ∧
      HasDerivAt (fun y => pvy (f y) i j σ)
        (v.rr i / (f τ).rr i * pvy (f τ) i j σ + pvx (f τ) i j σ * dlin (f τ) i j σ v) τ := by
  have hc0 := hcr.self_of_nhds
  obtain ⟨Dx, Dy⟩ := differentiableAt_pv (fun i c => (hd i c).differentiableAt) σ hcr
  have hA := Dx.hasDerivAt
  have hB := Dy.hasDerivAt
  set A := deriv (fun y => pvx (f y) i j σ) τ
  set B := deriv (fun y => pvy (f y) i j σ) τ
  set X := f τ with hX
  -- the two circle relations, differentiated
  have e1 : 2 * pvx X i j σ * A + 2 * pvy X i j σ * B - 2 * X.rr i * v.rr i = 0 := by
    have h1 := ((hA.pow 2).add (hB.pow 2)).sub ((hd i 2).pow 2)
    have := deriv_zero_of_eventually h1 (hcr.mono fun y hy => by
      have := (pv_circ hσ hy).1; simp only [V9.rr] at this
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; linarith)
    simp only [V9.rr]
    norm_num at this
    linear_combination this
  have e2 : 2 * (pvx X i j σ - (X.cx j - X.cx i)) * (A - (v.cx j - v.cx i)) +
      2 * (pvy X i j σ - (X.cy j - X.cy i)) * (B - (v.cy j - v.cy i)) - 2 * X.rr j * v.rr j = 0 := by
    have h1 := (((hA.sub ((hd j 0).sub (hd i 0))).pow 2).add ((hB.sub ((hd j 1).sub (hd i 1))).pow 2)).sub
      ((hd j 2).pow 2)
    have := deriv_zero_of_eventually h1 (hcr.mono fun y hy => by
      have := (pv_circ hσ hy).2; simp only [V9.rr, V9.cx, V9.cy] at this
      simp only [Pi.add_apply, Pi.sub_apply, Pi.pow_apply]; linarith)
    simp only [V9.rr, V9.cx, V9.cy]
    norm_num at this
    linear_combination this
  -- the claimed values meet the same relations
  have hd0 := hc0.1
  have hri := hc0.ri_pos
  have hrj := hc0.rj_pos
  have hh0 := trH_pos hc0
  have hd2 : cdist X i j ^ 2 = (X.cx j - X.cx i) ^ 2 + (X.cy j - X.cy i) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hh : trA (cdist X i j) (X.rr i) (X.rr j) ^ 2 + trH (cdist X i j) (X.rr i) (X.rr j) ^ 2 =
      X.rr i ^ 2 := by rw [trH_sq hc0]; ring
  have ha : 2 * cdist X i j * trA (cdist X i j) (X.rr i) (X.rr j) =
      cdist X i j ^ 2 + X.rr i ^ 2 - X.rr j ^ 2 := by
    unfold trA; field_simp
  have haji : trA (cdist X j i) (X.rr j) (X.rr i) = cdist X i j - trA (cdist X i j) (X.rr i) (X.rr j) := by
    rw [cdist_comm X j i]
    have := trA_add (cdist X i j) (X.rr i) (X.rr j) hd0.ne'
    linarith
  have hu : ((X.cx j - X.cx i) / cdist X i j) ^ 2 + ((X.cy j - X.cy i) / cdist X i j) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hd2]; exact div_self (by positivity)
  have ewx : X.cx j - X.cx i = cdist X i j * ((X.cx j - X.cx i) / cdist X i j) := by field_simp
  have ewy : X.cy j - X.cy i = cdist X i j * ((X.cy j - X.cy i) / cdist X i j) := by field_simp
  have hDl : 2 * cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j) * X.rr i * dlin X i j σ v =
      2 * X.rr i * trH (cdist X i j) (X.rr i) (X.rr j) *
          (-((X.cy j - X.cy i) / cdist X i j) * (v.cx j - v.cx i) +
            (X.cx j - X.cx i) / cdist X i j * (v.cy j - v.cy i)) -
        2 * σ * X.rr i * (cdist X i j - trA (cdist X i j) (X.rr i) (X.rr j)) *
          ((X.cx j - X.cx i) / cdist X i j * (v.cx j - v.cx i) +
            (X.cy j - X.cy i) / cdist X i j * (v.cy j - v.cy i)) +
        2 * σ * X.rr i * X.rr j * v.rr j - σ * (X.rr i ^ 2 + X.rr j ^ 2 - cdist X i j ^ 2) * v.rr i := by
    unfold dlin dAx dAy dVj dVi
    rw [haji]
    field_simp
    ring
  have hρ : X.rr i * (v.rr i / X.rr i) = v.rr i := by field_simp
  have t2 := vert_alg hd0.ne' hh0.ne' hri.ne' hu hh ha hσ hDl hρ
  rw [← ewx, ← ewy] at t2
  have e1' : pvx X i j σ * (A - (v.rr i / X.rr i * pvx X i j σ - pvy X i j σ * dlin X i j σ v)) +
      pvy X i j σ * (B - (v.rr i / X.rr i * pvy X i j σ + pvx X i j σ * dlin X i j σ v)) = 0 := by
    have hc := (pv_circ hσ hc0).1
    have : v.rr i / X.rr i * (pvx X i j σ ^ 2 + pvy X i j σ ^ 2) = X.rr i * v.rr i := by
      rw [hc]; field_simp
    linear_combination e1 / 2 - this
  have e2' : (pvx X i j σ - (X.cx j - X.cx i)) *
        (A - (v.rr i / X.rr i * pvx X i j σ - pvy X i j σ * dlin X i j σ v)) +
      (pvy X i j σ - (X.cy j - X.cy i)) *
        (B - (v.rr i / X.rr i * pvy X i j σ + pvx X i j σ * dlin X i j σ v)) = 0 := by
    unfold pvx pvy at e2 ⊢
    linear_combination e2 / 2 - t2
  -- the determinant
  have hdet : pvx X i j σ * (X.cy j - X.cy i) - pvy X i j σ * (X.cx j - X.cx i) =
      -(σ * trH (cdist X i j) (X.rr i) (X.rr j) * cdist X i j) := by
    unfold pvx pvy
    generalize (X.cx j - X.cx i) / cdist X i j = ux at hu ewx ⊢
    generalize (X.cy j - X.cy i) / cdist X i j = uy at hu ewy ⊢
    rw [ewx, ewy]
    linear_combination (-(σ * trH (cdist X i j) (X.rr i) (X.rr j) * cdist X i j)) * hu
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hσ
  have hdet0 : pvx X i j σ * (X.cy j - X.cy i) - pvy X i j σ * (X.cx j - X.cx i) ≠ 0 := by
    rw [hdet]; exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hσ0 hh0.ne') hd0.ne')
  set eA := A - (v.rr i / X.rr i * pvx X i j σ - pvy X i j σ * dlin X i j σ v)
  set eB := B - (v.rr i / X.rr i * pvy X i j σ + pvx X i j σ * dlin X i j σ v)
  have e3 : (X.cx j - X.cx i) * eA + (X.cy j - X.cy i) * eB = 0 := by linear_combination e1' - e2'
  have hA0 : eA = 0 := by
    have : eA * (pvx X i j σ * (X.cy j - X.cy i) - pvy X i j σ * (X.cx j - X.cx i)) = 0 := by
      linear_combination (X.cy j - X.cy i) * e1' - pvy X i j σ * e3
    exact (mul_eq_zero.mp this).resolve_right hdet0
  have hB0 : eB = 0 := by
    have : eB * (pvx X i j σ * (X.cy j - X.cy i) - pvy X i j σ * (X.cx j - X.cx i)) = 0 := by
      linear_combination pvx X i j σ * e3 - (X.cx j - X.cx i) * e1'
    exact (mul_eq_zero.mp this).resolve_right hdet0
  exact ⟨hA.congr_deriv (by linear_combination hA0), hB.congr_deriv (by linear_combination hB0)⟩

/-! ## The polar angle of a crossing point about the centre -/

/-- The polar angle about `cᵢ` of the exit point of disc `i` in direction `φ` from `z` (the angle of
`Fr`). -/
def thR (X : V9 ℝ) (zx zy : ℝ) (i : Fin 3) (φ : ℝ) : ℝ :=
  φ - Real.arcsin (rayS (zx - X.ent i 0, zy - X.ent i 1) φ / X.ent i 2)

theorem abs_rayS_lt {w : Pt} {r φ : ℝ} (hw : w.1 ^ 2 + w.2 ^ 2 < r ^ 2) (hr : 0 < r) :
    |rayS w φ| < r := by
  have h := rayP_sq_add_rayS_sq w φ
  have : rayS w φ ^ 2 < r ^ 2 := by nlinarith [sq_nonneg (rayP w φ)]
  exact abs_lt_of_sq_lt_sq this hr.le

/-- The crossing point in polar form about the centre of one of its discs, seen from a point `z`
strictly inside that disc: `X - cᵢ = rᵢ (cos θ, sin θ)` with `θ = thR (dirArg z X)`. -/
theorem cross_polar {X : V9 ℝ} {zx zy : ℝ} {c : Fin 6}
    (hcr : Cross (cdist X (crPair c).1 (crPair c).2) (X.rr (crPair c).1) (X.rr (crPair c).2))
    {i : Fin 3} (hi : i = (crPair c).1 ∨ i = (crPair c).2)
    (hz : (zx - X.cx i) ^ 2 + (zy - X.cy i) ^ 2 < X.rr i ^ 2) :
    pvx X i (vPartner c i) (vSign c i) =
        X.rr i * Real.cos (thR X zx zy i (dirArg (zx, zy) (crossOf X c))) ∧
      pvy X i (vPartner c i) (vSign c i) =
        X.rr i * Real.sin (thR X zx zy i (dirArg (zx, zy) (crossOf X c))) := by
  obtain ⟨v1, v2⟩ := vert_rel hcr hi
  have hs2 : sgnOf c ^ 2 = 1 := by rcases sgnOf_cases c with e | e <;> rw [e] <;> norm_num
  have hcp : Cross (pdist (csOf X (crPair c).1) (csOf X (crPair c).2)) (X.rr (crPair c).1)
      (X.rr (crPair c).2) := hcr
  have hon := crossPt_on_circles hcp hs2
  have hVi : ((crossOf X c).1 - (csOf X i).1) ^ 2 + ((crossOf X c).2 - (csOf X i).2) ^ 2 =
      X.rr i ^ 2 := by
    rcases hi with e | e <;> rw [e]
    · exact hon.1
    · exact hon.2
  have hri : 0 < X.rr i := by
    rcases hi with e | e <;> rw [e]
    · exact hcr.ri_pos
    · exact hcr.rj_pos
  obtain ⟨ec, es⟩ := radOf_vert (z := (zx, zy)) (c := csOf X i) hz hVi
  have hS := (abs_rayS_lt (w := (zx - X.cx i, zy - X.cy i)) (φ := dirArg (zx, zy) (crossOf X c)) hz hri).le
  obtain ⟨p1, p2⟩ := exit_polar hri hS
  unfold radOf at ec es
  unfold thR
  simp only [csOf] at ec es
  simp only [V9.cx, V9.cy, V9.rr] at v1 v2 ec es p1 p2 ⊢
  unfold pvx pvy
  simp only [V9.cx, V9.cy, V9.rr]
  constructor
  · rw [← v1]; linarith
  · rw [← v2]; linarith

theorem thR_diff {g w1 w2 r : ℝ → ℝ} {τ : ℝ} (hg : DifferentiableAt ℝ g τ)
    (h1 : DifferentiableAt ℝ w1 τ) (h2 : DifferentiableAt ℝ w2 τ) (hr : DifferentiableAt ℝ r τ)
    (hr0 : 0 < r τ) (hlt : |rayS (w1 τ, w2 τ) (g τ)| < r τ) :
    DifferentiableAt ℝ (fun y => g y - Real.arcsin (rayS (w1 y, w2 y) (g y) / r y)) τ := by
  have hS : DifferentiableAt ℝ (fun y => rayS (w1 y, w2 y) (g y)) τ := by
    unfold rayS
    exact (h1.mul hg.sin).sub (h2.mul hg.cos)
  have hq : DifferentiableAt ℝ (fun y => rayS (w1 y, w2 y) (g y) / r y) τ := hS.div hr hr0.ne'
  have hlt' : |(fun y => rayS (w1 y, w2 y) (g y) / r y) τ| < 1 := by
    show |rayS (w1 τ, w2 τ) (g τ) / r τ| < 1
    rw [abs_div, abs_of_pos hr0, div_lt_one hr0]; exact hlt
  generalize hQ : (fun y => rayS (w1 y, w2 y) (g y) / r y) = Q at hq hlt'
  have hQτ : rayS (w1 τ, w2 τ) (g τ) / r τ = Q τ := by rw [← hQ]
  have hasin : DifferentiableAt ℝ Real.arcsin (Q τ) :=
    Real.differentiableAt_arcsin.mpr
      ⟨by linarith [(abs_lt.mp hlt').1], by linarith [(abs_lt.mp hlt').2]⟩
  have hc : DifferentiableAt ℝ (fun y => Real.arcsin (Q y)) τ := hasin.comp τ hq
  have e : (fun y => g y - Real.arcsin (rayS (w1 y, w2 y) (g y) / r y)) =
      fun y => g y - Real.arcsin (Q y) := by rw [← hQ]
  rw [e]
  exact hg.sub hc

/-- **The derivative of the polar angle of a crossing point** along a curve is `dlin`. -/
theorem hasDerivAt_thR {f : ℝ → V9 ℝ} {v : V9 ℝ} {τ : ℝ}
    (hd : ∀ i c, HasDerivAt (fun y => (f y).ent i c) (v.ent i c) τ) {zx zy : ℝ} {c : Fin 6}
    (hcr : ∀ᶠ y in 𝓝 τ, Cross (cdist (f y) (crPair c).1 (crPair c).2) ((f y).rr (crPair c).1)
      ((f y).rr (crPair c).2))
    {i : Fin 3} (hi : i = (crPair c).1 ∨ i = (crPair c).2)
    (hz : ∀ᶠ y in 𝓝 τ, (zx - (f y).cx i) ^ 2 + (zy - (f y).cy i) ^ 2 < (f y).rr i ^ 2)
    (hs : (⟨(crossOf (f τ) c).1 - zx, (crossOf (f τ) c).2 - zy⟩ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun y => thR (f y) zx zy i (dirArg (zx, zy) (crossOf (f y) c)))
      (dlin (f τ) i (vPartner c i) (vSign c i) v) τ := by
  have hdd : ∀ i c, DifferentiableAt ℝ (fun y => (f y).ent i c) τ := fun i c => (hd i c).differentiableAt
  have hc0 := hcr.self_of_nhds
  have hz0 := hz.self_of_nhds
  have hri : 0 < (f τ).ent i 2 := by
    rcases hi with e | e <;> rw [e]
    · exact hc0.ri_pos
    · exact hc0.rj_pos
  obtain ⟨d1, d2⟩ := differentiableAt_crossOf hdd c (hcr.mono fun y hy => hy)
  have hΦ : DifferentiableAt ℝ (fun y => dirArg (zx, zy) (crossOf (f y) c)) τ :=
    differentiableAt_dirArg d1 d2 hs
  have hθd : DifferentiableAt ℝ
      (fun y => thR (f y) zx zy i (dirArg (zx, zy) (crossOf (f y) c))) τ :=
    thR_diff (g := fun y => dirArg (zx, zy) (crossOf (f y) c)) (w1 := fun y => zx - (f y).ent i 0)
      (w2 := fun y => zy - (f y).ent i 1) (r := fun y => (f y).ent i 2) hΦ
      ((differentiableAt_const zx).sub (hdd i 0)) ((differentiableAt_const zy).sub (hdd i 1))
      (hdd i 2) hri (abs_rayS_lt hz0 hri)
  have hθ := hθd.hasDerivAt
  generalize deriv (fun y => thR (f y) zx zy i (dirArg (zx, zy) (crossOf (f y) c))) τ = θ' at hθ
  -- the vertex in polar form near `τ`
  have hσ : (vSign c i : ℝ) ^ 2 = 1 := by rcases vSign_cases c i with e | e <;> rw [e] <;> norm_num
  have hcij : ∀ᶠ y in 𝓝 τ, Cross (cdist (f y) i (vPartner c i)) ((f y).rr i) ((f y).rr (vPartner c i)) := by
    refine hcr.mono fun y hy => ?_
    rcases hi with e | e
    · have hp : vPartner c i = (crPair c).2 := by subst e; simp [vPartner]
      rw [hp, e]; exact hy
    · have hne : i ≠ (crPair c).1 := by rw [e]; exact (ne_of_lt (crPair_lt c)).symm
      have hp : vPartner c i = (crPair c).1 := by simp [vPartner, hne]
      rw [hp, e, cdist_comm]; exact hy.symm
  obtain ⟨hPx, hPy⟩ := hasDerivAt_pv hd hσ hcij
  have hpol := (hcr.and hz).mono fun y hy => cross_polar (zx := zx) (zy := zy) hy.1 hi hy.2
  have hRc := (hd i 2).mul hθ.cos
  have hRs := (hd i 2).mul hθ.sin
  have u1 := hPx.unique (hRc.congr_of_eventuallyEq (hpol.mono fun y hy => hy.1))
  have u2 := hPy.unique (hRs.congr_of_eventuallyEq (hpol.mono fun y hy => hy.2))
  obtain ⟨p1, p2⟩ := hpol.self_of_nhds
  rw [p1, p2] at u1 u2
  generalize thR (f τ) zx zy i (dirArg (zx, zy) (crossOf (f τ) c)) = θ at u1 u2
  generalize dlin (f τ) i (vPartner c i) (vSign c i) v = D at u1 u2 ⊢
  simp only [V9.rr] at u1 u2
  have hsc := Real.sin_sq_add_cos_sq θ
  have e1 : v.ent i 2 / (f τ).ent i 2 * ((f τ).ent i 2 * Real.cos θ) = v.ent i 2 * Real.cos θ := by
    field_simp
  have e2 : v.ent i 2 / (f τ).ent i 2 * ((f τ).ent i 2 * Real.sin θ) = v.ent i 2 * Real.sin θ := by
    field_simp
  have k1 : (f τ).ent i 2 * Real.sin θ * (θ' - D) = 0 := by linear_combination u1 - e1
  have k2 : (f τ).ent i 2 * Real.cos θ * (θ' - D) = 0 := by linear_combination -u2 + e2
  have k3 : (f τ).ent i 2 * (θ' - D) = 0 := by
    linear_combination Real.sin θ * k1 + Real.cos θ * k2 - (f τ).ent i 2 * (θ' - D) * hsc
  have : θ' - D = 0 := (mul_eq_zero.mp k3).resolve_left hri.ne'
  exact hθ.congr_deriv (by linear_combination this)



end T3

end Gap2

end

end TSPConstantL2
