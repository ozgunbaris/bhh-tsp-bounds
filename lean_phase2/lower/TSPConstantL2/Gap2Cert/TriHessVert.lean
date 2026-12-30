/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriHessReal

/-!
# G12 (iii): the vertex identity behind the symmetry of the Hessian

* `dlin_geom`: the derivative of the vertex angle in terms of the two unit vectors of the vertex;
* `sym_alg`: the identity in those unit vectors (`linear_combination` found with `sympy`);
* **`vert_sym`**: `(Tvₐ(u, w) - Tvₐ(w, u)) - (Tv_b(u, w) - Tv_b(w, u)) = -(ωₐ(u, w) - ω_b(u, w))` for
  the two discs `a`, `b` of a vertex.
-/

open Set Filter Topology

namespace TSPConstantL2

noncomputable section

namespace Gap2

namespace T3

open TSPCheck TSPCheck.DirArith TSPConstant TSPConstant.DirArithModel
open BHHBounds (Pt)
open TSPCheckL2.Gap2.Tri (V9 crPair vPartner vSign)


/-- `dlin` with the denominators cleared. -/
theorem dlin_clear {X : V9 ℝ} {i j : Fin 3} {σ : ℝ} (hc : Cross (cdist X i j) (X.rr i) (X.rr j))
    (v : V9 ℝ) :
    2 * cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j) * X.rr i * dlin X i j σ v =
      2 * X.rr i * trH (cdist X i j) (X.rr i) (X.rr j) *
          (-((X.cy j - X.cy i) / cdist X i j) * (v.cx j - v.cx i) +
            (X.cx j - X.cx i) / cdist X i j * (v.cy j - v.cy i)) -
        2 * σ * X.rr i * (cdist X i j - trA (cdist X i j) (X.rr i) (X.rr j)) *
          ((X.cx j - X.cx i) / cdist X i j * (v.cx j - v.cx i) +
            (X.cy j - X.cy i) / cdist X i j * (v.cy j - v.cy i)) +
        2 * σ * X.rr i * X.rr j * v.rr j - σ * (X.rr i ^ 2 + X.rr j ^ 2 - cdist X i j ^ 2) * v.rr i := by
  have hd0 := hc.1
  have hri := hc.ri_pos
  have hh0 := trH_pos hc
  have haji : trA (cdist X j i) (X.rr j) (X.rr i) =
      cdist X i j - trA (cdist X i j) (X.rr i) (X.rr j) := by
    rw [cdist_comm X j i]
    have := trA_add (cdist X i j) (X.rr i) (X.rr j) hd0.ne'
    linarith
  unfold dlin dAx dAy dVj dVi
  rw [haji]
  field_simp
  ring

/-- **The derivative of the vertex angle in geometric form**: with `Eᵢ = (X - cᵢ)/rᵢ`,
`Eⱼ = (X - cⱼ)/rⱼ` and `S = Eᵢ × Eⱼ`, `S rᵢ α' = (wⱼ - wᵢ)·Eⱼ + wⱼᵣ - wᵢᵣ Eᵢ·Eⱼ`; stated multiplied
by `rᵢ rⱼ`. -/
theorem dlin_geom {X : V9 ℝ} {i j : Fin 3} {σ : ℝ} (hs : σ ^ 2 = 1)
    (hc : Cross (cdist X i j) (X.rr i) (X.rr j)) (w : V9 ℝ) :
    (pvx X i j σ * (pvy X i j σ - (X.cy j - X.cy i)) -
        pvy X i j σ * (pvx X i j σ - (X.cx j - X.cx i))) * (X.rr i * dlin X i j σ w) =
      X.rr i * ((w.cx j - w.cx i) * (pvx X i j σ - (X.cx j - X.cx i)) +
          (w.cy j - w.cy i) * (pvy X i j σ - (X.cy j - X.cy i))) +
        X.rr i * X.rr j * w.rr j -
        w.rr i * (pvx X i j σ * (pvx X i j σ - (X.cx j - X.cx i)) +
          pvy X i j σ * (pvy X i j σ - (X.cy j - X.cy i))) := by
  have hcl := dlin_clear (σ := σ) hc w
  have hd := hc.1
  have hh0 := trH_pos hc
  have h2 : 2 * cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j) ≠ 0 := by positivity
  apply mul_left_cancel₀ h2
  rw [show 2 * cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j) *
      ((pvx X i j σ * (pvy X i j σ - (X.cy j - X.cy i)) -
        pvy X i j σ * (pvx X i j σ - (X.cx j - X.cx i))) * (X.rr i * dlin X i j σ w)) =
      (pvx X i j σ * (pvy X i j σ - (X.cy j - X.cy i)) -
        pvy X i j σ * (pvx X i j σ - (X.cx j - X.cx i))) *
      (2 * cdist X i j * trH (cdist X i j) (X.rr i) (X.rr j) * X.rr i * dlin X i j σ w) by ring, hcl]
  have hd2 : cdist X i j ^ 2 = (X.cx j - X.cx i) ^ 2 + (X.cy j - X.cy i) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hh : trA (cdist X i j) (X.rr i) (X.rr j) ^ 2 + trH (cdist X i j) (X.rr i) (X.rr j) ^ 2 =
      X.rr i ^ 2 := by rw [trH_sq hc]; ring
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
  generalize trA (cdist X i j) (X.rr i) (X.rr j) = A at hh ha ⊢
  generalize trH (cdist X i j) (X.rr i) (X.rr j) = h at hh ⊢
  generalize cdist X i j = d at ha ⊢
  generalize X.rr i = ri at hh ha ⊢
  generalize X.rr j = rj at ha ⊢
  linear_combination (-2*A*d*h*ri*ux^3*(w.cx i) + 2*A*d*h*ri*ux^3*(w.cx j) - 2*A*d*h*ri*ux^2*uy*(w.cy i) + 2*A*d*h*ri*ux^2*uy*(w.cy j) - 2*A*d*h*ri*ux*uy^2*(w.cx i) + 2*A*d*h*ri*ux*uy^2*(w.cx j) - 2*A*d*h*ri*uy^3*(w.cy i) + 2*A*d*h*ri*uy^3*(w.cy j) + d^3*h*ux^2*(w.rr i) + d^3*h*uy^2*(w.rr i) + 2*d^2*h*ri*ux^3*(w.cx i) - 2*d^2*h*ri*ux^3*(w.cx j) + 2*d^2*h*ri*ux^2*uy*(w.cy i) - 2*d^2*h*ri*ux^2*uy*(w.cy j) + 2*d^2*h*ri*ux*uy^2*(w.cx i) - 2*d^2*h*ri*ux*uy^2*(w.cx j) + 2*d^2*h*ri*uy^3*(w.cy i) - 2*d^2*h*ri*uy^3*(w.cy j) + 2*d*h^3*ux^2*(w.rr i) + 2*d*h^3*uy^2*(w.rr i) - d*h*ri^2*ux^2*(w.rr i) - d*h*ri^2*uy^2*(w.rr i) + 2*d*h*ri*rj*ux^2*(w.rr j) + 2*d*h*ri*rj*uy^2*(w.rr j) - d*h*rj^2*ux^2*(w.rr i) - d*h*rj^2*uy^2*(w.rr i)) * hs + (2*d*h*ux^2*(w.rr i) + 2*d*h*uy^2*(w.rr i) - 2*d*ri*σ*ux^3*(w.cy i) + 2*d*ri*σ*ux^3*(w.cy j) + 2*d*ri*σ*ux^2*uy*(w.cx i) - 2*d*ri*σ*ux^2*uy*(w.cx j) - 2*d*ri*σ*ux*uy^2*(w.cy i) + 2*d*ri*σ*ux*uy^2*(w.cy j) + 2*d*ri*σ*ux*(w.cy i) - 2*d*ri*σ*ux*(w.cy j) + 2*d*ri*σ*uy^3*(w.cx i) - 2*d*ri*σ*uy^3*(w.cx j) - 2*d*ri*σ*uy*(w.cx i) + 2*d*ri*σ*uy*(w.cx j)) * hh + (2*A^2*d*ri*σ*ux*(w.cy i) - 2*A^2*d*ri*σ*ux*(w.cy j) - 2*A^2*d*ri*σ*uy*(w.cx i) + 2*A^2*d*ri*σ*uy*(w.cx j) - 2*A*d^2*h*(w.rr i) - 2*A*d*h*ri*ux*(w.cx i) + 2*A*d*h*ri*ux*(w.cx j) - 2*A*d*h*ri*uy*(w.cy i) + 2*A*d*h*ri*uy*(w.cy j) + d^3*h*(w.rr i) + 2*d^2*h*ri*ux*(w.cx i) - 2*d^2*h*ri*ux*(w.cx j) + 2*d^2*h*ri*uy*(w.cy i) - 2*d^2*h*ri*uy*(w.cy j) + d*h*ri^2*(w.rr i) + 2*d*h*ri*rj*(w.rr j) - d*h*rj^2*(w.rr i) - 2*d*ri^3*σ*ux*(w.cy i) + 2*d*ri^3*σ*ux*(w.cy j) + 2*d*ri^3*σ*uy*(w.cx i) - 2*d*ri^3*σ*uy*(w.cx j)) * hu + (-d*h*(w.rr i)) * ha

/-- The vertex seen from the other disc. -/
theorem pv_swap {X : V9 ℝ} {i j : Fin 3} (σ : ℝ) (hd : cdist X i j ≠ 0) :
    pvx X j i (-σ) = pvx X i j σ - (X.cx j - X.cx i) ∧
      pvy X j i (-σ) = pvy X i j σ - (X.cy j - X.cy i) := by
  have e1 : cdist X j i = cdist X i j := cdist_comm X j i
  have e2 : trA (cdist X i j) (X.rr j) (X.rr i) =
      cdist X i j - trA (cdist X i j) (X.rr i) (X.rr j) := by
    have := trA_add (cdist X i j) (X.rr i) (X.rr j) hd; linarith
  have e3 : trH (cdist X i j) (X.rr j) (X.rr i) = trH (cdist X i j) (X.rr i) (X.rr j) :=
    (trH_symm _ _ _).symm
  unfold pvx pvy
  rw [e1, e2, e3]
  constructor <;> field_simp <;> ring

/-- The symmetry identity in terms of the two unit vectors of a vertex. -/
theorem sym_alg {ax ay ex ey Daw Dau Dbw Dbu ua0 ua1 ua2 ub0 ub1 ub2 wa0 wa1 wa2 wb0 wb1 wb2 : ℝ}
    (hS0 : ax * ey - ay * ex ≠ 0) (ha : ax ^ 2 + ay ^ 2 = 1) (hb : ex ^ 2 + ey ^ 2 = 1)
    (h1 : (ax * ey - ay * ex) * Daw =
      (wb0 - wa0) * ex + (wb1 - wa1) * ey + wb2 - wa2 * (ax * ex + ay * ey))
    (h2 : (ax * ey - ay * ex) * Dau =
      (ub0 - ua0) * ex + (ub1 - ua1) * ey + ub2 - ua2 * (ax * ex + ay * ey))
    (h3 : (ex * ay - ey * ax) * Dbw =
      (wa0 - wb0) * ax + (wa1 - wb1) * ay + wa2 - wb2 * (ex * ax + ey * ay))
    (h4 : (ex * ay - ey * ax) * Dbu =
      (ua0 - ub0) * ax + (ua1 - ub1) * ay + ua2 - ub2 * (ex * ax + ey * ay)) :
    ((ax * ua0 + ay * ua1 + ua2) * Daw + wa2 * (ay * ua0 - ax * ua1) -
        ((ax * wa0 + ay * wa1 + wa2) * Dau + ua2 * (ay * wa0 - ax * wa1))) -
      ((ex * ub0 + ey * ub1 + ub2) * Dbw + wb2 * (ey * ub0 - ex * ub1) -
        ((ex * wb0 + ey * wb1 + wb2) * Dbu + ub2 * (ey * wb0 - ex * wb1))) =
      -((ua0 * wa1 - ua1 * wa0) - (ub0 * wb1 - ub1 * wb0)) := by
  have key : (ax * ey - ay * ex) * (((ax * ua0 + ay * ua1 + ua2) * Daw + wa2 * (ay * ua0 - ax * ua1) -
        ((ax * wa0 + ay * wa1 + wa2) * Dau + ua2 * (ay * wa0 - ax * wa1))) -
      ((ex * ub0 + ey * ub1 + ub2) * Dbw + wb2 * (ey * ub0 - ex * ub1) -
        ((ex * wb0 + ey * wb1 + wb2) * Dbu + ub2 * (ey * wb0 - ex * wb1)))) =
      (ax * ey - ay * ex) * (-((ua0 * wa1 - ua1 * wa0) - (ub0 * wb1 - ub1 * wb0))) := by
    linear_combination (ax * ua0 + ay * ua1 + ua2) * h1 - (ax * wa0 + ay * wa1 + wa2) * h2 +
      (ex * ub0 + ey * ub1 + ub2) * h3 - (ex * wb0 + ey * wb1 + wb2) * h4 +
      (-ex * ua0 * wa2 + ex * ua2 * wa0 - ey * ua1 * wa2 + ey * ua2 * wa1) * ha +
      (-ax * ub0 * wb2 + ax * ub2 * wb0 - ay * ub1 * wb2 + ay * ub2 * wb1) * hb
  exact mul_left_cancel₀ hS0 key

/-- The term of one vertex for disc `i` in the bilinear form of the Hessian (without the angle part). -/
def Tv (X : V9 ℝ) (i j : Fin 3) (σ : ℝ) (u w : V9 ℝ) : ℝ :=
  X.rr i * ((pvx X i j σ * u.cx i + pvy X i j σ * u.cy i) / X.rr i + u.rr i) * dlin X i j σ w +
    w.rr i * (pvy X i j σ * u.cx i - pvx X i j σ * u.cy i) / X.rr i

/-- `uₓ w_y - u_y wₓ` for disc `i`. -/
def om (i : Fin 3) (u w : V9 ℝ) : ℝ := u.cx i * w.cy i - u.cy i * w.cx i

/-- **The vertex identity behind the symmetry of the Hessian.** -/
theorem vert_sym (X u w : V9 ℝ) {a b : Fin 3} {σ : ℝ} (hs : σ ^ 2 = 1)
    (hc : Cross (cdist X a b) (X.rr a) (X.rr b)) :
    (Tv X a b σ u w - Tv X a b σ w u) - (Tv X b a (-σ) u w - Tv X b a (-σ) w u) =
      -(om a u w - om b u w) := by
  have hd := hc.1
  have hra := hc.ri_pos
  have hrb := hc.rj_pos
  have hh0 := trH_pos hc
  have hcb : Cross (cdist X b a) (X.rr b) (X.rr a) := by rw [cdist_comm]; exact hc.symm
  have hs' : (-σ) ^ 2 = 1 := by rw [neg_sq]; exact hs
  obtain ⟨sx, sy⟩ := pv_swap (i := a) (j := b) σ hd.ne'
  obtain ⟨c1, c2⟩ := pv_circ hs hc
  have g1 := dlin_geom hs hc w
  have g2 := dlin_geom hs hc u
  have g3 := dlin_geom hs' hcb w
  have g4 := dlin_geom hs' hcb u
  -- the determinant
  have hd2 : cdist X a b ^ 2 = (X.cx b - X.cx a) ^ 2 + (X.cy b - X.cy a) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hu : ((X.cx b - X.cx a) / cdist X a b) ^ 2 + ((X.cy b - X.cy a) / cdist X a b) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← hd2]; exact div_self (by positivity)
  have hdet : pvx X a b σ * (pvy X a b σ - (X.cy b - X.cy a)) -
      pvy X a b σ * (pvx X a b σ - (X.cx b - X.cx a)) =
      σ * trH (cdist X a b) (X.rr a) (X.rr b) * cdist X a b := by
    have ewx : X.cx b - X.cx a = cdist X a b * ((X.cx b - X.cx a) / cdist X a b) := by field_simp
    have ewy : X.cy b - X.cy a = cdist X a b * ((X.cy b - X.cy a) / cdist X a b) := by field_simp
    unfold pvx pvy
    generalize (X.cx b - X.cx a) / cdist X a b = ux at hu ewx ⊢
    generalize (X.cy b - X.cy a) / cdist X a b = uy at hu ewy ⊢
    rw [ewx, ewy]
    linear_combination (σ * trH (cdist X a b) (X.rr a) (X.rr b) * cdist X a b) * hu
  have hσ0 : σ ≠ 0 := by rintro rfl; norm_num at hs
  have hΔ : pvx X a b σ * (pvy X a b σ - (X.cy b - X.cy a)) -
      pvy X a b σ * (pvx X a b σ - (X.cx b - X.cx a)) ≠ 0 := by
    rw [hdet]; exact mul_ne_zero (mul_ne_zero hσ0 hh0.ne') hd.ne'
  rw [sx, sy] at g3 g4
  have e4 : X.cx a - X.cx b = -(X.cx b - X.cx a) := by ring
  have e5 : X.cy a - X.cy b = -(X.cy b - X.cy a) := by ring
  rw [e4, e5] at g3 g4
  -- the Tv in the form of `sym_alg`
  have hTa : ∀ u w : V9 ℝ, Tv X a b σ u w =
      (pvx X a b σ / X.rr a * u.cx a + pvy X a b σ / X.rr a * u.cy a + u.rr a) *
        (X.rr a * dlin X a b σ w) +
      w.rr a * (pvy X a b σ / X.rr a * u.cx a - pvx X a b σ / X.rr a * u.cy a) := by
    intro u w; unfold Tv; ring
  have hTb : ∀ u w : V9 ℝ, Tv X b a (-σ) u w =
      ((pvx X a b σ - (X.cx b - X.cx a)) / X.rr b * u.cx b +
          (pvy X a b σ - (X.cy b - X.cy a)) / X.rr b * u.cy b + u.rr b) *
        (X.rr b * dlin X b a (-σ) w) +
      w.rr b * ((pvy X a b σ - (X.cy b - X.cy a)) / X.rr b * u.cx b -
        (pvx X a b σ - (X.cx b - X.cx a)) / X.rr b * u.cy b) := by
    intro u w; unfold Tv; rw [sx, sy]; ring
  rw [hTa u w, hTa w u, hTb u w, hTb w u]
  unfold om
  -- the abbreviations
  generalize hP : pvx X a b σ = P at c1 c2 g1 g2 g3 g4 hΔ ⊢
  generalize hQ : pvy X a b σ = Q at c1 c2 g1 g2 g3 g4 hΔ ⊢
  generalize X.cx b - X.cx a = wx at c2 g1 g2 g3 g4 hΔ ⊢
  generalize X.cy b - X.cy a = wy at c2 g1 g2 g3 g4 hΔ ⊢
  generalize hra' : X.rr a = ra at hra c1 g1 g2 g3 g4 ⊢
  generalize hrb' : X.rr b = rb at hrb c2 g1 g2 g3 g4 ⊢
  have hra0 : ra ≠ 0 := hra.ne'
  have hrb0 : rb ≠ 0 := hrb.ne'
  have hS : P / ra * ((Q - wy) / rb) - Q / ra * ((P - wx) / rb) =
      (P * (Q - wy) - Q * (P - wx)) / (ra * rb) := by ring
  have hxa : ra * ra⁻¹ = 1 := mul_inv_cancel₀ hra0
  have hxb : rb * rb⁻¹ = 1 := mul_inv_cancel₀ hrb0
  have hSb : (P - wx) / rb * (Q / ra) - (Q - wy) / rb * (P / ra) =
      ((P - wx) * ((Q - wy) - -wy) - (Q - wy) * ((P - wx) - -wx)) / (ra * rb) := by ring
  refine sym_alg ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hS]; exact div_ne_zero hΔ (mul_ne_zero hra0 hrb0)
  · rw [div_pow, div_pow, ← add_div, c1]; exact div_self (pow_ne_zero 2 hra0)
  · rw [div_pow, div_pow, ← add_div, c2]; exact div_self (pow_ne_zero 2 hrb0)
  · calc (P / ra * ((Q - wy) / rb) - Q / ra * ((P - wx) / rb)) * (ra * dlin X a b σ w)
        = (P * (Q - wy) - Q * (P - wx)) * (ra * dlin X a b σ w) / (ra * rb) := by rw [hS]; ring
      _ = _ := by
        rw [g1]
        linear_combination (((w.cx b - w.cx a) * (P - wx) + (w.cy b - w.cy a) * (Q - wy)) * rb⁻¹ +
          w.rr b * (rb * rb⁻¹)) * hxa + w.rr b * hxb
  · calc (P / ra * ((Q - wy) / rb) - Q / ra * ((P - wx) / rb)) * (ra * dlin X a b σ u)
        = (P * (Q - wy) - Q * (P - wx)) * (ra * dlin X a b σ u) / (ra * rb) := by rw [hS]; ring
      _ = _ := by
        rw [g2]
        linear_combination (((u.cx b - u.cx a) * (P - wx) + (u.cy b - u.cy a) * (Q - wy)) * rb⁻¹ +
          u.rr b * (rb * rb⁻¹)) * hxa + u.rr b * hxb
  · calc ((P - wx) / rb * (Q / ra) - (Q - wy) / rb * (P / ra)) * (rb * dlin X b a (-σ) w)
        = ((P - wx) * ((Q - wy) - -wy) - (Q - wy) * ((P - wx) - -wx)) * (rb * dlin X b a (-σ) w) /
          (ra * rb) := by rw [hSb]; ring
      _ = _ := by
        rw [g3]
        linear_combination (((w.cx a - w.cx b) * ((P - wx) - -wx) +
          (w.cy a - w.cy b) * ((Q - wy) - -wy)) * ra⁻¹ + w.rr a * (ra * ra⁻¹)) * hxb + w.rr a * hxa
  · calc ((P - wx) / rb * (Q / ra) - (Q - wy) / rb * (P / ra)) * (rb * dlin X b a (-σ) u)
        = ((P - wx) * ((Q - wy) - -wy) - (Q - wy) * ((P - wx) - -wx)) * (rb * dlin X b a (-σ) u) /
          (ra * rb) := by rw [hSb]; ring
      _ = _ := by
        rw [g4]
        linear_combination (((u.cx a - u.cx b) * ((P - wx) - -wx) +
          (u.cy a - u.cy b) * ((Q - wy) - -wy)) * ra⁻¹ + u.rr a * (ra * ra⁻¹)) * hxb + u.rr a * hxa

end T3

end Gap2

end

end TSPConstantL2
