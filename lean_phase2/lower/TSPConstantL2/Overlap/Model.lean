/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Overlap.Chebyshev

/-!
# The seven-atom model and Corollary O1 (the overlap chain)

Statement O1 of `lean_lower2/PLAN.md` Section 3.3, second part: Corollary O1 of
`gap2/overlap/DESIGN_OVERLAP.md` (Section 4.4 of the proof note).

The seven atoms of `(X, B₂, B₃)` outside `O` carry independent Poisson counts
`X_o, S₂, S₃, S₂₃, Y_a, Y_b, Y_s` (fields `xo, s2, s3, s23, ya, yb, ys` of `Means7`): `X` only, the
shared atoms `X ∩ B₂ \ B₃`, `X ∩ B₃ \ B₂`, `X ∩ B₂ ∩ B₃`, and `B₂` only, `B₃` only, `B₂ ∩ B₃` outside
`X`. With `N_X = X_o + S₂ + S₃ + S₂₃`, `N₂ = Y_a + S₂ + Y_s + S₂₃`, `N₃ = Y_b + S₃ + Y_s + S₂₃`,

`Φ = P(N_X ≤ K, N₂ ≥ m₂, N₃ ≥ m₃)`.

`Phi` is written in the form conditional on the shared counts,
`Φ = E_{S₂,S₃,S₂₃}[P(X_o ≤ K - S₂ - S₃ - S₂₃) J(m₂ - S₂ - S₂₃, m₃ - S₃ - S₂₃; Y_a, Y_b, Y_s)]`,
with `Jf a b s m₂ m₃ = P(Y_a + Y_s ≥ m₂, Y_b + Y_s ≥ m₃)`. Its identification with the law
`Measure.pi` of the seven atom counts of `Gap2.atomLaw` (so `Φ(σ) = Gap2.pBad23`, Lemma O0) is
statement G5 of the plan and is not proved here (open item of `RECORD_S1_overlap.md`).

Main results:
* `Phi_step2`, `Phi_step3`, `Phi_step23`: moving `ε` of mean from the two private atoms of one
  side pair into the shared atom lowers `Φ` by exactly `E[chebRem]` (Lemma O1), which is `≥ 0`;
* `Phi_zero_shared`: with no shared mass `Φ = Q · J`, the Harris product of DESIGN Lemma 5;
* `Phi_anti_shared` and `overlap_chain` (Corollary O1): for `0 ≤ ν ≤ σ`,
  `Φ(σ) ≤ Φ(ν) ≤ Φ(0) = P(Po(A) ≤ K) J(m₂, m₃; a₂, a₃, U)`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TSPConstantL2.Overlap

noncomputable section

/-! ### `J` and its splittings -/

/-- `J(m₂, m₃; a, b, s) = P(Y_a + Y_s ≥ m₂, Y_b + Y_s ≥ m₃)` for independent Poisson
`Y_a, Y_b, Y_s` of means `a, b, s`. -/
def Jf (a b s : ℝ≥0) (m2 m3 : ℤ) : ℝ :=
  ∫ y, sf a (m2 - y) * sf b (m3 - y) ∂poissonMeasure s

theorem abs_sf_mul_sf_le (a b : ℝ≥0) (m m' : ℤ) : |sf a m * sf b m'| ≤ 1 := by
  rw [abs_mul]
  exact mul_le_one₀ (abs_sf_le a m) (abs_nonneg _) (abs_sf_le b m')

theorem abs_Jf_le (a b s : ℝ≥0) (m2 m3 : ℤ) : |Jf a b s m2 m3| ≤ 1 :=
  abs_integral_le fun y => abs_sf_mul_sf_le a b _ _

theorem Jf_nonneg (a b s : ℝ≥0) (m2 m3 : ℤ) : 0 ≤ Jf a b s m2 m3 :=
  integral_nonneg fun y => mul_nonneg (sf_nonneg a _) (sf_nonneg b _)

theorem Jf_le_one (a b s : ℝ≥0) (m2 m3 : ℤ) : Jf a b s m2 m3 ≤ 1 :=
  (le_abs_self _).trans (abs_Jf_le a b s m2 m3)

/-- `J` is nonincreasing in both thresholds. -/
theorem Jf_anti (a b s : ℝ≥0) {m2 m2' m3 m3' : ℤ} (h2 : m2 ≤ m2') (h3 : m3 ≤ m3') :
    Jf a b s m2' m3' ≤ Jf a b s m2 m3 :=
  integral_mono_bdd (fun y => abs_sf_mul_sf_le a b _ _) (fun y => abs_sf_mul_sf_le a b _ _)
    fun y => mul_le_mul (sf_anti a (by omega)) (sf_anti b (by omega)) (sf_nonneg b _)
      (sf_nonneg a _)

/-- Splitting the private mean `a`: `J(m₂, m₃; a + ε, b, s) = E_W J(m₂ - W, m₃; a, b, s)`. -/
theorem Jf_add_a (a b s ε : ℝ≥0) (m2 m3 : ℤ) :
    Jf (a + ε) b s m2 m3 = ∫ w, Jf a b s (m2 - w) m3 ∂poissonMeasure ε := by
  unfold Jf
  simp_rw [sf_add a ε]
  have h1 : ∀ y : ℕ, (∫ w, sf a (m2 - y - w) ∂poissonMeasure ε) * sf b (m3 - y) =
      ∫ w, sf a (m2 - y - w) * sf b (m3 - y) ∂poissonMeasure ε := fun y =>
    (integral_mul_const _ _).symm
  simp_rw [h1]
  rw [integral_swap_bdd (fun y w => sf a (m2 - y - w) * sf b (m3 - y))
    fun y w => abs_sf_mul_sf_le a b _ _]
  congr 1; funext w; congr 1; funext y
  rw [show m2 - (y : ℤ) - w = m2 - w - y by ring]

/-- Splitting the private mean `b`. -/
theorem Jf_add_b (a b s ε : ℝ≥0) (m2 m3 : ℤ) :
    Jf a (b + ε) s m2 m3 = ∫ w, Jf a b s m2 (m3 - w) ∂poissonMeasure ε := by
  unfold Jf
  simp_rw [sf_add b ε]
  have h1 : ∀ y : ℕ, sf a (m2 - y) * (∫ w, sf b (m3 - y - w) ∂poissonMeasure ε) =
      ∫ w, sf a (m2 - y) * sf b (m3 - y - w) ∂poissonMeasure ε := fun y =>
    (integral_const_mul _ _).symm
  simp_rw [h1]
  rw [integral_swap_bdd (fun y w => sf a (m2 - y) * sf b (m3 - y - w))
    fun y w => abs_sf_mul_sf_le a b _ _]
  congr 1; funext w; congr 1; funext y
  rw [show m3 - (y : ℤ) - w = m3 - w - y by ring]

/-- Splitting the mean `s` of the atom shared by `B₂` and `B₃`. -/
theorem Jf_add_s (a b s ε : ℝ≥0) (m2 m3 : ℤ) :
    Jf a b (s + ε) m2 m3 = ∫ w, Jf a b s (m2 - w) (m3 - w) ∂poissonMeasure ε := by
  unfold Jf
  rw [integral_po_add' s ε _ fun y => abs_sf_mul_sf_le a b _ _]
  congr 1; funext w; congr 1; funext y
  push_cast
  rw [show m2 - ((y : ℤ) + w) = m2 - w - y by ring, show m3 - ((y : ℤ) + w) = m3 - w - y by ring]

/-! ### Triple averages over the shared counts -/

/-- `E[F(S₂, S₃, S₂₃)]` for independent Poisson counts of means `s2, s3, s23`. -/
def E3 (s2 s3 s23 : ℝ≥0) (F : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∫ j2, ∫ j3, ∫ j23, F j2 j3 j23 ∂poissonMeasure s23 ∂poissonMeasure s3 ∂poissonMeasure s2

theorem abs_E3_le (s2 s3 s23 : ℝ≥0) {F : ℕ → ℕ → ℕ → ℝ} {C : ℝ} (h : ∀ i j k, |F i j k| ≤ C) :
    |E3 s2 s3 s23 F| ≤ C :=
  abs_integral_le fun i => abs_integral_le fun j => abs_integral_le fun k => h i j k

theorem E3_sub (s2 s3 s23 : ℝ≥0) {F G : ℕ → ℕ → ℕ → ℝ} {C D : ℝ} (hF : ∀ i j k, |F i j k| ≤ C)
    (hG : ∀ i j k, |G i j k| ≤ D) :
    E3 s2 s3 s23 F - E3 s2 s3 s23 G = E3 s2 s3 s23 fun i j k => F i j k - G i j k := by
  unfold E3
  rw [← integral_sub_bdd (fun i => abs_integral_le fun j => abs_integral_le fun k => hF i j k)
    (fun i => abs_integral_le fun j => abs_integral_le fun k => hG i j k)]
  congr 1; funext i
  rw [← integral_sub_bdd (fun j => abs_integral_le fun k => hF i j k)
    (fun j => abs_integral_le fun k => hG i j k)]
  congr 1; funext j
  rw [← integral_sub_bdd (fun k => hF i j k) (fun k => hG i j k)]

theorem E3_nonneg (s2 s3 s23 : ℝ≥0) {F : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, 0 ≤ F i j k) :
    0 ≤ E3 s2 s3 s23 F :=
  integral_nonneg fun i => integral_nonneg fun j => integral_nonneg fun k => h i j k

theorem E3_congr (s2 s3 s23 : ℝ≥0) {F G : ℕ → ℕ → ℕ → ℝ} (h : ∀ i j k, F i j k = G i j k) :
    E3 s2 s3 s23 F = E3 s2 s3 s23 G := by
  unfold E3; simp only [h]

theorem E3_zero (F : ℕ → ℕ → ℕ → ℝ) : E3 0 0 0 F = F 0 0 0 := by
  unfold E3; simp only [integral_po_zero]

theorem E3_zero23 (s2 : ℝ≥0) (F : ℕ → ℕ → ℕ → ℝ) :
    E3 s2 0 0 F = ∫ j2, F j2 0 0 ∂poissonMeasure s2 := by
  unfold E3; simp only [integral_po_zero]

theorem E3_zero3 (s2 s3 : ℝ≥0) (F : ℕ → ℕ → ℕ → ℝ) :
    E3 s2 s3 0 F = ∫ j2, ∫ j3, F j2 j3 0 ∂poissonMeasure s3 ∂poissonMeasure s2 := by
  unfold E3; simp only [integral_po_zero]

/-- Splitting the first shared mean. -/
theorem E3_split2 (s2 s3 s23 ε : ℝ≥0) {F : ℕ → ℕ → ℕ → ℝ} {C : ℝ}
    (h : ∀ i j k, |F i j k| ≤ C) :
    E3 (s2 + ε) s3 s23 F =
      E3 s2 s3 s23 fun i j k => ∫ w, F (i + w) j k ∂poissonMeasure ε := by
  have h1 := integral_po_add s2 ε
    (fun i => ∫ j, ∫ k, F i j k ∂poissonMeasure s23 ∂poissonMeasure s3)
    (fun i => abs_integral_le fun j => abs_integral_le fun k => h i j k)
  have h2 : ∀ i : ℕ, ∫ w, (∫ j, ∫ k, F (i + w) j k ∂poissonMeasure s23 ∂poissonMeasure s3)
      ∂poissonMeasure ε = ∫ j, ∫ k, ∫ w, F (i + w) j k ∂poissonMeasure ε ∂poissonMeasure s23
      ∂poissonMeasure s3 := by
    intro i
    have h3 := integral_swap_bdd (μ := poissonMeasure ε) (ν := poissonMeasure s3)
      (fun w j => ∫ k, F (i + w) j k ∂poissonMeasure s23)
      fun w j => abs_integral_le fun k => h _ j k
    rw [h3]
    refine integral_congr_ae (ae_of_all _ fun j => ?_)
    exact integral_swap_bdd (μ := poissonMeasure ε) (ν := poissonMeasure s23)
      (fun w k => F (i + w) j k) fun w k => h _ j k
  unfold E3
  rw [h1]
  exact integral_congr_ae (ae_of_all _ h2)

/-- Splitting the second shared mean. -/
theorem E3_split3 (s2 s3 s23 ε : ℝ≥0) {F : ℕ → ℕ → ℕ → ℝ} {C : ℝ}
    (h : ∀ i j k, |F i j k| ≤ C) :
    E3 s2 (s3 + ε) s23 F =
      E3 s2 s3 s23 fun i j k => ∫ w, F i (j + w) k ∂poissonMeasure ε := by
  have h2 : ∀ i : ℕ, ∫ j, ∫ k, F i j k ∂poissonMeasure s23 ∂poissonMeasure (s3 + ε) =
      ∫ j, ∫ k, ∫ w, F i (j + w) k ∂poissonMeasure ε ∂poissonMeasure s23 ∂poissonMeasure s3 := by
    intro i
    rw [integral_po_add s3 ε (fun j => ∫ k, F i j k ∂poissonMeasure s23)
      (fun j => abs_integral_le fun k => h i j k)]
    refine integral_congr_ae (ae_of_all _ fun j => ?_)
    exact integral_swap_bdd (μ := poissonMeasure ε) (ν := poissonMeasure s23)
      (fun w k => F i (j + w) k) fun w k => h i _ k
  unfold E3
  exact integral_congr_ae (ae_of_all _ h2)

/-- Splitting the third shared mean. -/
theorem E3_split23 (s2 s3 s23 ε : ℝ≥0) {F : ℕ → ℕ → ℕ → ℝ} {C : ℝ}
    (h : ∀ i j k, |F i j k| ≤ C) :
    E3 s2 s3 (s23 + ε) F =
      E3 s2 s3 s23 fun i j k => ∫ w, F i j (k + w) ∂poissonMeasure ε := by
  unfold E3
  refine integral_congr_ae (ae_of_all _ fun i => ?_)
  refine integral_congr_ae (ae_of_all _ fun j => ?_)
  exact integral_po_add s23 ε (fun k => F i j k) fun k => h i j k

/-! ### The seven-atom probability -/

/-- The means of the seven atom counts. -/
structure Means7 where
  /-- `X` only (outside `B₂ ∪ B₃ ∪ O`). -/
  xo : ℝ≥0
  /-- `X ∩ B₂ \ (B₃ ∪ O)`. -/
  s2 : ℝ≥0
  /-- `X ∩ B₃ \ (B₂ ∪ O)`. -/
  s3 : ℝ≥0
  /-- `X ∩ B₂ ∩ B₃ \ O`. -/
  s23 : ℝ≥0
  /-- `B₂` only, outside `X`. -/
  ya : ℝ≥0
  /-- `B₃` only, outside `X`. -/
  yb : ℝ≥0
  /-- `B₂ ∩ B₃` outside `X`. -/
  ys : ℝ≥0

/-- The integrand of `Phi` given the shared counts `(j₂, j₃, j₂₃)`. -/
def phiCond (K m2 m3 : ℤ) (M : Means7) (j2 j3 j23 : ℕ) : ℝ :=
  cdf M.xo (K - j2 - j3 - j23) * Jf M.ya M.yb M.ys (m2 - j2 - j23) (m3 - j3 - j23)

/-- `Φ = P(N_X ≤ K, N₂ ≥ m₂, N₃ ≥ m₃)` for the seven independent atom counts. -/
def Phi (K m2 m3 : ℤ) (M : Means7) : ℝ := E3 M.s2 M.s3 M.s23 (phiCond K m2 m3 M)

theorem abs_cdf_mul_Jf_le (μ a b s : ℝ≥0) (k m2 m3 : ℤ) : |cdf μ k * Jf a b s m2 m3| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ (abs_cdf_le μ k) (abs_nonneg _) (abs_Jf_le a b s m2 m3)

theorem abs_phiCond_le (K m2 m3 : ℤ) (M : Means7) (j2 j3 j23 : ℕ) :
    |phiCond K m2 m3 M j2 j3 j23| ≤ 1 := abs_cdf_mul_Jf_le _ _ _ _ _ _ _

theorem Phi_nonneg (K m2 m3 : ℤ) (M : Means7) : 0 ≤ Phi K m2 m3 M :=
  E3_nonneg _ _ _ fun _ _ _ => mul_nonneg (cdf_nonneg _ _) (Jf_nonneg _ _ _ _ _)

theorem Phi_le_one (K m2 m3 : ℤ) (M : Means7) : Phi K m2 m3 M ≤ 1 :=
  (le_abs_self _).trans (abs_E3_le _ _ _ fun i j k => abs_phiCond_le K m2 m3 M i j k)

/-- **The Harris product (DESIGN Lemma 5)**: with no shared mass the two sides are independent,
`Φ = P(Po(x_o) ≤ K) J(m₂, m₃; y_a, y_b, y_s)`. -/
theorem Phi_zero_shared (K m2 m3 : ℤ) (xo ya yb ys : ℝ≥0) :
    Phi K m2 m3 ⟨xo, 0, 0, 0, ya, yb, ys⟩ = cdf xo K * Jf ya yb ys m2 m3 := by
  unfold Phi
  rw [E3_zero]
  simp [phiCond]

/-! ### One shared atom at a time (Lemma O1 applied) -/

/-- The side functions of the step for the atom `X ∩ B₂ \ B₃`: `φ` (the `X` side) and `ψ` (the
`B` side) as functions of the count `w` moved into the shared atom. -/
def phi2 (K : ℤ) (xo : ℝ≥0) (j2 j3 j23 : ℕ) (w : ℕ) : ℝ := cdf xo (K - j2 - j3 - j23 - w)

def psi2 (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) (w : ℕ) : ℝ :=
  Jf ya yb ys (m2 - j2 - j23 - w) (m3 - j3 - j23)

def psi3 (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) (w : ℕ) : ℝ :=
  Jf ya yb ys (m2 - j2 - j23) (m3 - j3 - j23 - w)

def psi23 (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) (w : ℕ) : ℝ :=
  Jf ya yb ys (m2 - j2 - j23 - w) (m3 - j3 - j23 - w)

theorem phi2_anti (K : ℤ) (xo : ℝ≥0) (j2 j3 j23 : ℕ) : Antitone (phi2 K xo j2 j3 j23) :=
  fun _ _ h => cdf_mono xo (by have := Int.ofNat_le.2 h; omega)

theorem psi2_mono (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) :
    Monotone (psi2 m2 m3 ya yb ys j2 j3 j23) :=
  fun _ _ h => Jf_anti ya yb ys (by have := Int.ofNat_le.2 h; omega) le_rfl

theorem psi3_mono (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) :
    Monotone (psi3 m2 m3 ya yb ys j2 j3 j23) :=
  fun _ _ h => Jf_anti ya yb ys le_rfl (by have := Int.ofNat_le.2 h; omega)

theorem psi23_mono (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 : ℕ) :
    Monotone (psi23 m2 m3 ya yb ys j2 j3 j23) :=
  fun _ _ h => Jf_anti ya yb ys (by have := Int.ofNat_le.2 h; omega)
    (by have := Int.ofNat_le.2 h; omega)

theorem abs_phi2_le (K : ℤ) (xo : ℝ≥0) (j2 j3 j23 w : ℕ) : |phi2 K xo j2 j3 j23 w| ≤ 1 :=
  abs_cdf_le _ _

theorem abs_psi2_le (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 w : ℕ) :
    |psi2 m2 m3 ya yb ys j2 j3 j23 w| ≤ 1 := abs_Jf_le _ _ _ _ _

theorem abs_psi3_le (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 w : ℕ) :
    |psi3 m2 m3 ya yb ys j2 j3 j23 w| ≤ 1 := abs_Jf_le _ _ _ _ _

theorem abs_psi23_le (m2 m3 : ℤ) (ya yb ys : ℝ≥0) (j2 j3 j23 w : ℕ) :
    |psi23 m2 m3 ya yb ys j2 j3 j23 w| ≤ 1 := abs_Jf_le _ _ _ _ _

/-- **Step for the atom `X ∩ B₂ \ B₃` (Lemma O1)**: moving `ε` of mean from `X` only and from
`B₂` only into the shared atom lowers `Φ` by the averaged exact remainder. -/
theorem Phi_step2 (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys ε : ℝ≥0) :
    Phi K m2 m3 ⟨xo + ε, s2, s3, s23, ya + ε, yb, ys⟩ -
        Phi K m2 m3 ⟨xo, s2 + ε, s3, s23, ya, yb, ys⟩ =
      E3 s2 s3 s23 fun i j k =>
        chebRem ε (phi2 K xo i j k) (psi2 m2 m3 ya yb ys i j k) := by
  unfold Phi
  simp only
  rw [E3_split2 s2 s3 s23 ε (abs_phiCond_le K m2 m3 _)]
  have h1 : ∀ i j k : ℕ, phiCond K m2 m3 ⟨xo + ε, s2, s3, s23, ya + ε, yb, ys⟩ i j k =
      (∫ w, phi2 K xo i j k w ∂poissonMeasure ε) *
        ∫ w, psi2 m2 m3 ya yb ys i j k w ∂poissonMeasure ε := by
    intro i j k
    simp only [phiCond, phi2, psi2]
    rw [cdf_add, Jf_add_a]
  have h2 : ∀ i j k : ℕ, (∫ w, phiCond K m2 m3 ⟨xo, s2 + ε, s3, s23, ya, yb, ys⟩ (i + w) j k
      ∂poissonMeasure ε) = ∫ w, phi2 K xo i j k w * psi2 m2 m3 ya yb ys i j k w
      ∂poissonMeasure ε := by
    intro i j k
    congr 1; funext w
    simp only [phiCond, phi2, psi2]
    push_cast
    rw [show K - ((i : ℤ) + w) - j - k = K - i - j - k - w by ring,
      show m2 - ((i : ℤ) + w) - k = m2 - i - k - w by ring]
  rw [E3_congr _ _ _ h1, E3_congr _ _ _ h2,
    E3_sub _ _ _ (C := 1) (D := 1) (fun i j k => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_integral_le fun w => abs_phi2_le K xo i j k w) (abs_nonneg _)
        (abs_integral_le fun w => abs_psi2_le m2 m3 ya yb ys i j k w))
    (fun i j k => abs_integral_le fun w => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_phi2_le K xo i j k w) (abs_nonneg _)
        (abs_psi2_le m2 m3 ya yb ys i j k w))]
  exact E3_congr _ _ _ fun i j k =>
    cheb_identity ε (abs_phi2_le K xo i j k) (abs_psi2_le m2 m3 ya yb ys i j k)

/-- **Step for the atom `X ∩ B₃ \ B₂`.** -/
theorem Phi_step3 (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys ε : ℝ≥0) :
    Phi K m2 m3 ⟨xo + ε, s2, s3, s23, ya, yb + ε, ys⟩ -
        Phi K m2 m3 ⟨xo, s2, s3 + ε, s23, ya, yb, ys⟩ =
      E3 s2 s3 s23 fun i j k =>
        chebRem ε (phi2 K xo i j k) (psi3 m2 m3 ya yb ys i j k) := by
  unfold Phi
  simp only
  rw [E3_split3 s2 s3 s23 ε (abs_phiCond_le K m2 m3 _)]
  have h1 : ∀ i j k : ℕ, phiCond K m2 m3 ⟨xo + ε, s2, s3, s23, ya, yb + ε, ys⟩ i j k =
      (∫ w, phi2 K xo i j k w ∂poissonMeasure ε) *
        ∫ w, psi3 m2 m3 ya yb ys i j k w ∂poissonMeasure ε := by
    intro i j k
    simp only [phiCond, phi2, psi3]
    rw [cdf_add, Jf_add_b]
  have h2 : ∀ i j k : ℕ, (∫ w, phiCond K m2 m3 ⟨xo, s2, s3 + ε, s23, ya, yb, ys⟩ i (j + w) k
      ∂poissonMeasure ε) = ∫ w, phi2 K xo i j k w * psi3 m2 m3 ya yb ys i j k w
      ∂poissonMeasure ε := by
    intro i j k
    congr 1; funext w
    simp only [phiCond, phi2, psi3]
    push_cast
    rw [show K - i - ((j : ℤ) + w) - k = K - i - j - k - w by ring,
      show m3 - ((j : ℤ) + w) - k = m3 - j - k - w by ring]
  rw [E3_congr _ _ _ h1, E3_congr _ _ _ h2,
    E3_sub _ _ _ (C := 1) (D := 1) (fun i j k => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_integral_le fun w => abs_phi2_le K xo i j k w) (abs_nonneg _)
        (abs_integral_le fun w => abs_psi3_le m2 m3 ya yb ys i j k w))
    (fun i j k => abs_integral_le fun w => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_phi2_le K xo i j k w) (abs_nonneg _)
        (abs_psi3_le m2 m3 ya yb ys i j k w))]
  exact E3_congr _ _ _ fun i j k =>
    cheb_identity ε (abs_phi2_le K xo i j k) (abs_psi3_le m2 m3 ya yb ys i j k)

/-- **Step for the atom `X ∩ B₂ ∩ B₃`**: the `B`-side copy belongs to `B₂ ∩ B₃` outside `X` and
lowers both thresholds (control 2 of check C1). -/
theorem Phi_step23 (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys ε : ℝ≥0) :
    Phi K m2 m3 ⟨xo + ε, s2, s3, s23, ya, yb, ys + ε⟩ -
        Phi K m2 m3 ⟨xo, s2, s3, s23 + ε, ya, yb, ys⟩ =
      E3 s2 s3 s23 fun i j k =>
        chebRem ε (phi2 K xo i j k) (psi23 m2 m3 ya yb ys i j k) := by
  unfold Phi
  simp only
  rw [E3_split23 s2 s3 s23 ε (abs_phiCond_le K m2 m3 _)]
  have h1 : ∀ i j k : ℕ, phiCond K m2 m3 ⟨xo + ε, s2, s3, s23, ya, yb, ys + ε⟩ i j k =
      (∫ w, phi2 K xo i j k w ∂poissonMeasure ε) *
        ∫ w, psi23 m2 m3 ya yb ys i j k w ∂poissonMeasure ε := by
    intro i j k
    simp only [phiCond, phi2, psi23]
    rw [cdf_add, Jf_add_s]
  have h2 : ∀ i j k : ℕ, (∫ w, phiCond K m2 m3 ⟨xo, s2, s3, s23 + ε, ya, yb, ys⟩ i j (k + w)
      ∂poissonMeasure ε) = ∫ w, phi2 K xo i j k w * psi23 m2 m3 ya yb ys i j k w
      ∂poissonMeasure ε := by
    intro i j k
    congr 1; funext w
    simp only [phiCond, phi2, psi23]
    push_cast
    rw [show K - i - j - ((k : ℤ) + w) = K - i - j - k - w by ring,
      show m2 - i - ((k : ℤ) + w) = m2 - i - k - w by ring,
      show m3 - j - ((k : ℤ) + w) = m3 - j - k - w by ring]
  rw [E3_congr _ _ _ h1, E3_congr _ _ _ h2,
    E3_sub _ _ _ (C := 1) (D := 1) (fun i j k => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_integral_le fun w => abs_phi2_le K xo i j k w) (abs_nonneg _)
        (abs_integral_le fun w => abs_psi23_le m2 m3 ya yb ys i j k w))
    (fun i j k => abs_integral_le fun w => by
      rw [abs_mul]
      exact mul_le_one₀ (abs_phi2_le K xo i j k w) (abs_nonneg _)
        (abs_psi23_le m2 m3 ya yb ys i j k w))]
  exact E3_congr _ _ _ fun i j k =>
    cheb_identity ε (abs_phi2_le K xo i j k) (abs_psi23_le m2 m3 ya yb ys i j k)

theorem Phi_step2_le (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys ε : ℝ≥0) :
    Phi K m2 m3 ⟨xo, s2 + ε, s3, s23, ya, yb, ys⟩ ≤
      Phi K m2 m3 ⟨xo + ε, s2, s3, s23, ya + ε, yb, ys⟩ := by
  have h := Phi_step2 K m2 m3 xo s2 s3 s23 ya yb ys ε
  have := E3_nonneg s2 s3 s23 fun i j k =>
    chebRem_nonneg ε (phi2_anti K xo i j k) (psi2_mono m2 m3 ya yb ys i j k)
  linarith

theorem Phi_step3_le (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys ε : ℝ≥0) :
    Phi K m2 m3 ⟨xo, s2, s3 + ε, s23, ya, yb, ys⟩ ≤
      Phi K m2 m3 ⟨xo + ε, s2, s3, s23, ya, yb + ε, ys⟩ := by
  have h := Phi_step3 K m2 m3 xo s2 s3 s23 ya yb ys ε
  have := E3_nonneg s2 s3 s23 fun i j k =>
    chebRem_nonneg ε (phi2_anti K xo i j k) (psi3_mono m2 m3 ya yb ys i j k)
  linarith

theorem Phi_step23_le (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys ε : ℝ≥0) :
    Phi K m2 m3 ⟨xo, s2, s3, s23 + ε, ya, yb, ys⟩ ≤
      Phi K m2 m3 ⟨xo + ε, s2, s3, s23, ya, yb, ys + ε⟩ := by
  have h := Phi_step23 K m2 m3 xo s2 s3 s23 ya yb ys ε
  have := E3_nonneg s2 s3 s23 fun i j k =>
    chebRem_nonneg ε (phi2_anti K xo i j k) (psi23_mono m2 m3 ya yb ys i j k)
  linarith

/-- `Φ` does not increase when mass `d₂, d₃, d₂₃` moves from the private atoms into the shared
atoms (Corollary O1, monotonicity). -/
theorem Phi_anti_shared (K m2 m3 : ℤ) (xo s2 s3 s23 ya yb ys d2 d3 d23 : ℝ≥0) :
    Phi K m2 m3 ⟨xo, s2 + d2, s3 + d3, s23 + d23, ya, yb, ys⟩ ≤
      Phi K m2 m3 ⟨xo + d2 + d3 + d23, s2, s3, s23, ya + d2, yb + d3, ys + d23⟩ := by
  calc Phi K m2 m3 ⟨xo, s2 + d2, s3 + d3, s23 + d23, ya, yb, ys⟩
      ≤ Phi K m2 m3 ⟨xo + d23, s2 + d2, s3 + d3, s23, ya, yb, ys + d23⟩ :=
        Phi_step23_le K m2 m3 xo _ _ s23 ya yb ys d23
    _ ≤ Phi K m2 m3 ⟨xo + d23 + d3, s2 + d2, s3, s23, ya, yb + d3, ys + d23⟩ :=
        Phi_step3_le K m2 m3 (xo + d23) _ s3 s23 ya yb _ d3
    _ ≤ Phi K m2 m3 ⟨xo + d23 + d3 + d2, s2, s3, s23, ya + d2, yb + d3, ys + d23⟩ :=
        Phi_step2_le K m2 m3 (xo + d23 + d3) s2 s3 s23 ya _ _ d2
    _ = Phi K m2 m3 ⟨xo + d2 + d3 + d23, s2, s3, s23, ya + d2, yb + d3, ys + d23⟩ := by
        congr 2; ring

/-- The means of the model at shared areas `ν` (DESIGN_OVERLAP Section 4.1): `A - |ν|`, `ν₂`, `ν₃`,
`ν₂₃`, `a₂ - ν₂`, `a₃ - ν₃`, `U - ν₂₃`. -/
def meansAt (A a2 a3 U ν2 ν3 ν23 : ℝ≥0) : Means7 :=
  ⟨A - (ν2 + ν3 + ν23), ν2, ν3, ν23, a2 - ν2, a3 - ν3, U - ν23⟩

/-- `Φ(ν)` of DESIGN_OVERLAP Section 4.1. -/
def PhiNu (K m2 m3 : ℤ) (A a2 a3 U ν2 ν3 ν23 : ℝ≥0) : ℝ :=
  Phi K m2 m3 (meansAt A a2 a3 U ν2 ν3 ν23)

/-- **Corollary O1 (overlap chain)**: for `0 ≤ ν ≤ σ` componentwise with nonnegative means at `σ`
(`|σ| ≤ A`, `σ₂ ≤ a₂`, `σ₃ ≤ a₃`, `σ₂₃ ≤ U`),
`Φ(σ) ≤ Φ(ν) ≤ Φ(0) = P(Po(A) ≤ K) J(m₂, m₃; a₂, a₃, U)`. -/
theorem overlap_chain (K m2 m3 : ℤ) {A a2 a3 U σ2 σ3 σ23 ν2 ν3 ν23 : ℝ≥0}
    (hA : σ2 + σ3 + σ23 ≤ A) (h2 : σ2 ≤ a2) (h3 : σ3 ≤ a3) (h23 : σ23 ≤ U)
    (hν2 : ν2 ≤ σ2) (hν3 : ν3 ≤ σ3) (hν23 : ν23 ≤ σ23) :
    PhiNu K m2 m3 A a2 a3 U σ2 σ3 σ23 ≤ PhiNu K m2 m3 A a2 a3 U ν2 ν3 ν23 ∧
      PhiNu K m2 m3 A a2 a3 U ν2 ν3 ν23 ≤ PhiNu K m2 m3 A a2 a3 U 0 0 0 ∧
      PhiNu K m2 m3 A a2 a3 U 0 0 0 = cdf A K * Jf a2 a3 U m2 m3 := by
  -- write every mean additively
  obtain ⟨d2, rfl⟩ := exists_add_of_le hν2
  obtain ⟨d3, rfl⟩ := exists_add_of_le hν3
  obtain ⟨d23, rfl⟩ := exists_add_of_le hν23
  obtain ⟨x, rfl⟩ := exists_add_of_le hA
  obtain ⟨ya, rfl⟩ := exists_add_of_le h2
  obtain ⟨yb, rfl⟩ := exists_add_of_le h3
  obtain ⟨ys, rfl⟩ := exists_add_of_le h23
  have hx : ν2 + d2 + (ν3 + d3) + (ν23 + d23) + x - (ν2 + ν3 + ν23) = x + d2 + d3 + d23 := by
    rw [show ν2 + d2 + (ν3 + d3) + (ν23 + d23) + x = (ν2 + ν3 + ν23) + (x + d2 + d3 + d23) by
      ring, add_tsub_cancel_left]
  have hya : ν2 + d2 + ya - ν2 = ya + d2 := by
    rw [show ν2 + d2 + ya = ν2 + (ya + d2) by ring, add_tsub_cancel_left]
  have hyb : ν3 + d3 + yb - ν3 = yb + d3 := by
    rw [show ν3 + d3 + yb = ν3 + (yb + d3) by ring, add_tsub_cancel_left]
  have hys : ν23 + d23 + ys - ν23 = ys + d23 := by
    rw [show ν23 + d23 + ys = ν23 + (ys + d23) by ring, add_tsub_cancel_left]
  have e0 : meansAt (ν2 + d2 + (ν3 + d3) + (ν23 + d23) + x) (ν2 + d2 + ya) (ν3 + d3 + yb)
      (ν23 + d23 + ys) 0 0 0 = ⟨x + (ν2 + d2) + (ν3 + d3) + (ν23 + d23), 0, 0, 0,
        ya + (ν2 + d2), yb + (ν3 + d3), ys + (ν23 + d23)⟩ := by
    simp only [meansAt, add_zero, tsub_zero]
    congr 1 <;> ring
  have eν : meansAt (ν2 + d2 + (ν3 + d3) + (ν23 + d23) + x) (ν2 + d2 + ya) (ν3 + d3 + yb)
      (ν23 + d23 + ys) ν2 ν3 ν23 = ⟨x + d2 + d3 + d23, ν2, ν3, ν23, ya + d2, yb + d3,
        ys + d23⟩ := by
    simp only [meansAt, hx, hya, hyb, hys]
  have eσ : meansAt (ν2 + d2 + (ν3 + d3) + (ν23 + d23) + x) (ν2 + d2 + ya) (ν3 + d3 + yb)
      (ν23 + d23 + ys) (ν2 + d2) (ν3 + d3) (ν23 + d23) =
        ⟨x, ν2 + d2, ν3 + d3, ν23 + d23, ya, yb, ys⟩ := by
    simp only [meansAt, add_tsub_cancel_left]
  unfold PhiNu
  rw [e0, eν, eσ]
  refine ⟨Phi_anti_shared K m2 m3 x ν2 ν3 ν23 ya yb ys d2 d3 d23, ?_, ?_⟩
  · have h := Phi_anti_shared K m2 m3 (x + d2 + d3 + d23) 0 0 0 (ya + d2) (yb + d3) (ys + d23)
      ν2 ν3 ν23
    simp only [zero_add] at h
    convert h using 3 <;> ring
  · rw [Phi_zero_shared]
    congr 2 <;> ring

end

end TSPConstantL2.Overlap
