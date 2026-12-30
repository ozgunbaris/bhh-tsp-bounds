/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.TriRadial
import TSPConstant.Prob.Poisson.Basic.Weights

/-!
# G12, integrand step: `J` as an explicit function of the Poisson means, and its derivatives

`J(m₂, m₃; a, b, U) = P(Y_a + Y_s ≥ m₂, Y_b + Y_s ≥ m₃)` for independent Poisson counts of means
`a, b, U` (`Y_s` the count of the shared atom) is written as the finite sum
`Jexp m₂ m₃ a b U = Σ_{k < M} p_U(k) T(m₂ - k; a) T(m₃ - k; b) + T(M; U)`, `M = max(m₂, m₃)`,
with the Poisson weights `pw` (phase 1) and the upper tail `ptail m A = 1 - Σ_{j<m} pw A j`.

* `hasDerivAt_pw_comp`, `hasDerivAt_ptail_comp`: `d/dA pw A k = pw A (k-1) - pw A k`,
  `d/dA ptail m A = pw A (m-1)`; the derivatives are again finite sums of the same weights, so
  second derivatives follow by applying the same lemmas once more.
* `contDiff_Jexp`: `Jexp` is `C^n` in `(a, b, U)` for every `n`.
* `hasDerivAt_Jexp_comp`: the derivative of `Jexp` along a curve `τ ↦ (a, b, U)`, the chain rule
  through the areas (and from them through the cell maps).
* `prodPoisson_eq_Jexp`: the probability under the product of the three Poisson laws equals `Jexp`;
  with `atomProb_two_counts` (`Gap2Prob/Atoms.lean`) this identifies `Jg` with `Jexp` at the atom
  areas.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

namespace Gap2

/-- `P(Poisson(A) ≥ m)`. -/
def ptail (m : ℕ) (A : ℝ) : ℝ := 1 - ∑ j ∈ Finset.range m, pw A j

/-- `d/dA ptail m A`: `0` for `m = 0`, `pw A (m - 1)` otherwise. -/
def dtail : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, A => pw A m

/-- `d/dA pw A k`. -/
def dpw : ℕ → ℝ → ℝ
  | 0, A => -pw A 0
  | k + 1, A => pw A k - pw A (k + 1)

theorem hasDerivAt_pw (k : ℕ) (A : ℝ) : HasDerivAt (fun x => pw x k) (dpw k A) A := by
  have he := (Real.hasDerivAt_exp (-A)).comp A (hasDerivAt_neg A)
  have h := (he.mul ((hasDerivAt_id' A).pow k)).div_const (k.factorial : ℝ)
  unfold pw
  refine h.congr_deriv ?_
  cases k with
  | zero => simp [dpw, pw]
  | succ k =>
    simp only [dpw, pw, Function.comp_apply, Pi.mul_apply, Pi.pow_apply, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_succ, Nat.add_sub_cancel]
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    field_simp
    ring

theorem hasDerivAt_ptail (m : ℕ) (A : ℝ) : HasDerivAt (ptail m) (dtail m A) A := by
  induction m with
  | zero =>
    have : ptail 0 = fun _ => (1 : ℝ) := by funext x; simp [ptail]
    rw [this]; exact hasDerivAt_const A 1
  | succ m ih =>
    have hs : ptail (m + 1) = fun x => ptail m x - pw x m := by
      funext x; simp only [ptail, Finset.sum_range_succ]; ring
    rw [hs]
    refine (ih.sub (hasDerivAt_pw m A)).congr_deriv ?_
    cases m with
    | zero => simp [dtail, dpw]
    | succ m => simp [dtail, dpw]

theorem hasDerivAt_pw_comp {a : ℝ → ℝ} {a' τ : ℝ} (ha : HasDerivAt a a' τ) (k : ℕ) :
    HasDerivAt (fun y => pw (a y) k) (dpw k (a τ) * a') τ :=
  (hasDerivAt_pw k (a τ)).comp τ ha

theorem hasDerivAt_ptail_comp {a : ℝ → ℝ} {a' τ : ℝ} (ha : HasDerivAt a a' τ) (m : ℕ) :
    HasDerivAt (fun y => ptail m (a y)) (dtail m (a τ) * a') τ :=
  (hasDerivAt_ptail m (a τ)).comp τ ha

/-- `J` as an explicit function of the means of the two private atoms and the shared atom. -/
def Jexp (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), pw U k * ptail (m2 - k) a * ptail (m3 - k) b +
    ptail (max m2 m3) U

theorem contDiff_pw (k : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n fun x : ℝ => pw x k := by
  unfold pw; fun_prop

theorem contDiff_ptail (m : ℕ) {n : WithTop ℕ∞} : ContDiff ℝ n (ptail m) := by
  unfold ptail
  exact contDiff_const.sub (ContDiff.sum fun j _ => contDiff_pw j)

/-- `Jexp` is `C^n` in the three means. -/
theorem contDiff_Jexp (m2 m3 : ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ × ℝ => Jexp m2 m3 p.1 p.2.1 p.2.2 := by
  unfold Jexp
  refine (ContDiff.sum fun k _ => ?_).add ((contDiff_ptail _).comp (contDiff_snd.comp contDiff_snd))
  exact (((contDiff_pw k).comp (contDiff_snd.comp contDiff_snd)).mul
    ((contDiff_ptail _).comp contDiff_fst)).mul ((contDiff_ptail _).comp (contDiff_fst.comp contDiff_snd))

/-- `∂J/∂a`. -/
def Jda (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), pw U k * dtail (m2 - k) a * ptail (m3 - k) b

/-- `∂J/∂b`. -/
def Jdb (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), pw U k * ptail (m2 - k) a * dtail (m3 - k) b

/-- `∂J/∂U`. -/
def JdU (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), dpw k U * ptail (m2 - k) a * ptail (m3 - k) b +
    dtail (max m2 m3) U

/-- **The derivative of `J` along a curve of means** `τ ↦ (a, b, U)`. -/
theorem hasDerivAt_Jexp_comp {a b U : ℝ → ℝ} {a' b' U' τ : ℝ} (ha : HasDerivAt a a' τ)
    (hb : HasDerivAt b b' τ) (hU : HasDerivAt U U' τ) (m2 m3 : ℕ) :
    HasDerivAt (fun y => Jexp m2 m3 (a y) (b y) (U y))
      (Jda m2 m3 (a τ) (b τ) (U τ) * a' + Jdb m2 m3 (a τ) (b τ) (U τ) * b' +
        JdU m2 m3 (a τ) (b τ) (U τ) * U') τ := by
  have hk : ∀ k ∈ Finset.range (max m2 m3), HasDerivAt
      (fun y => pw (U y) k * ptail (m2 - k) (a y) * ptail (m3 - k) (b y))
      (dpw k (U τ) * U' * ptail (m2 - k) (a τ) * ptail (m3 - k) (b τ) +
        pw (U τ) k * (dtail (m2 - k) (a τ) * a') * ptail (m3 - k) (b τ) +
        pw (U τ) k * ptail (m2 - k) (a τ) * (dtail (m3 - k) (b τ) * b')) τ := by
    intro k _
    have h := ((hasDerivAt_pw_comp hU k).mul (hasDerivAt_ptail_comp ha (m2 - k))).mul
      (hasDerivAt_ptail_comp hb (m3 - k))
    refine h.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have h0 := (HasDerivAt.fun_sum (u := Finset.range (max m2 m3))
    (A := fun k y => pw (U y) k * ptail (m2 - k) (a y) * ptail (m3 - k) (b y)) hk).add
    (hasDerivAt_ptail_comp hU (max m2 m3))
  have h : HasDerivAt (fun y => Jexp m2 m3 (a y) (b y) (U y)) _ τ := h0
  refine h.congr_deriv ?_
  have e : ∀ k ∈ Finset.range (max m2 m3),
      dpw k (U τ) * U' * ptail (m2 - k) (a τ) * ptail (m3 - k) (b τ) +
        pw (U τ) k * (dtail (m2 - k) (a τ) * a') * ptail (m3 - k) (b τ) +
        pw (U τ) k * ptail (m2 - k) (a τ) * (dtail (m3 - k) (b τ) * b') =
      pw (U τ) k * dtail (m2 - k) (a τ) * ptail (m3 - k) (b τ) * a' +
        pw (U τ) k * ptail (m2 - k) (a τ) * dtail (m3 - k) (b τ) * b' +
        dpw k (U τ) * ptail (m2 - k) (a τ) * ptail (m3 - k) (b τ) * U' := fun k _ => by ring
  rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul]
  unfold Jda Jdb JdU
  ring

/-! ## Second derivatives -/

/-- `d²/dA² ptail m A`. -/
def d2tail : ℕ → ℝ → ℝ
  | 0, _ => 0
  | m + 1, A => dpw m A

/-- `d²/dA² pw A k`. -/
def d2pw : ℕ → ℝ → ℝ
  | 0, A => -dpw 0 A
  | k + 1, A => dpw k A - dpw (k + 1) A

theorem hasDerivAt_dtail (m : ℕ) (A : ℝ) : HasDerivAt (dtail m) (d2tail m A) A := by
  cases m with
  | zero =>
    have : dtail 0 = fun _ => (0 : ℝ) := by funext x; rfl
    rw [this]; exact hasDerivAt_const A 0
  | succ m => exact hasDerivAt_pw m A

theorem hasDerivAt_dpw (k : ℕ) (A : ℝ) : HasDerivAt (dpw k) (d2pw k A) A := by
  cases k with
  | zero =>
    have : dpw 0 = fun x => -pw x 0 := by funext x; rfl
    rw [this]; exact (hasDerivAt_pw 0 A).neg
  | succ k =>
    have : dpw (k + 1) = fun x => pw x k - pw x (k + 1) := by funext x; rfl
    rw [this]; exact (hasDerivAt_pw k A).sub (hasDerivAt_pw (k + 1) A)

/-- The derivative along a curve of a finite sum of products `f_k(U) g_k(a) h_k(b)`. -/
theorem hasDerivAt_sum_triple {s : Finset ℕ} {f g h f' g' h' : ℕ → ℝ → ℝ}
    (hf : ∀ k x, HasDerivAt (f k) (f' k x) x) (hg : ∀ k x, HasDerivAt (g k) (g' k x) x)
    (hh : ∀ k x, HasDerivAt (h k) (h' k x) x) {a b U : ℝ → ℝ} {a' b' U' τ : ℝ}
    (ha : HasDerivAt a a' τ) (hb : HasDerivAt b b' τ) (hU : HasDerivAt U U' τ) :
    HasDerivAt (fun y => ∑ k ∈ s, f k (U y) * g k (a y) * h k (b y))
      ((∑ k ∈ s, f k (U τ) * g' k (a τ) * h k (b τ)) * a' +
        (∑ k ∈ s, f k (U τ) * g k (a τ) * h' k (b τ)) * b' +
        (∑ k ∈ s, f' k (U τ) * g k (a τ) * h k (b τ)) * U') τ := by
  have hk : ∀ k ∈ s, HasDerivAt (fun y => f k (U y) * g k (a y) * h k (b y))
      (f k (U τ) * g' k (a τ) * h k (b τ) * a' + f k (U τ) * g k (a τ) * h' k (b τ) * b' +
        f' k (U τ) * g k (a τ) * h k (b τ) * U') τ := by
    intro k _
    have e1 : HasDerivAt (fun y => f k (U y)) (f' k (U τ) * U') τ := (hf k (U τ)).comp τ hU
    have e2 : HasDerivAt (fun y => g k (a y)) (g' k (a τ) * a') τ := (hg k (a τ)).comp τ ha
    have e3 : HasDerivAt (fun y => h k (b y)) (h' k (b τ) * b') τ := (hh k (b τ)).comp τ hb
    refine ((e1.mul e2).mul e3).congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have h0 := HasDerivAt.fun_sum (u := s)
    (A := fun k y => f k (U y) * g k (a y) * h k (b y)) hk
  refine h0.congr_deriv ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul]

/-- `∂²J/∂a²`. -/
def Jaa (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), pw U k * d2tail (m2 - k) a * ptail (m3 - k) b

/-- `∂²J/∂a∂b`. -/
def Jab (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), pw U k * dtail (m2 - k) a * dtail (m3 - k) b

/-- `∂²J/∂a∂U`. -/
def JaU (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), dpw k U * dtail (m2 - k) a * ptail (m3 - k) b

/-- `∂²J/∂b²`. -/
def Jbb (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), pw U k * ptail (m2 - k) a * d2tail (m3 - k) b

/-- `∂²J/∂b∂U`. -/
def JbU (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), dpw k U * ptail (m2 - k) a * dtail (m3 - k) b

/-- `∂²J/∂U²`. -/
def JUU (m2 m3 : ℕ) (a b U : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (max m2 m3), d2pw k U * ptail (m2 - k) a * ptail (m3 - k) b +
    d2tail (max m2 m3) U

theorem hasDerivAt_Jda_comp {a b U : ℝ → ℝ} {a' b' U' τ : ℝ} (ha : HasDerivAt a a' τ)
    (hb : HasDerivAt b b' τ) (hU : HasDerivAt U U' τ) (m2 m3 : ℕ) :
    HasDerivAt (fun y => Jda m2 m3 (a y) (b y) (U y))
      (Jaa m2 m3 (a τ) (b τ) (U τ) * a' + Jab m2 m3 (a τ) (b τ) (U τ) * b' +
        JaU m2 m3 (a τ) (b τ) (U τ) * U') τ :=
  hasDerivAt_sum_triple (f := fun k x => pw x k) (g := fun k => dtail (m2 - k))
    (h := fun k => ptail (m3 - k)) (fun k x => hasDerivAt_pw k x)
    (fun k x => hasDerivAt_dtail (m2 - k) x) (fun k x => hasDerivAt_ptail (m3 - k) x) ha hb hU

theorem hasDerivAt_Jdb_comp {a b U : ℝ → ℝ} {a' b' U' τ : ℝ} (ha : HasDerivAt a a' τ)
    (hb : HasDerivAt b b' τ) (hU : HasDerivAt U U' τ) (m2 m3 : ℕ) :
    HasDerivAt (fun y => Jdb m2 m3 (a y) (b y) (U y))
      (Jab m2 m3 (a τ) (b τ) (U τ) * a' + Jbb m2 m3 (a τ) (b τ) (U τ) * b' +
        JbU m2 m3 (a τ) (b τ) (U τ) * U') τ :=
  hasDerivAt_sum_triple (f := fun k x => pw x k) (g := fun k => ptail (m2 - k))
    (h := fun k => dtail (m3 - k)) (fun k x => hasDerivAt_pw k x)
    (fun k x => hasDerivAt_ptail (m2 - k) x) (fun k x => hasDerivAt_dtail (m3 - k) x) ha hb hU

theorem hasDerivAt_JdU_comp {a b U : ℝ → ℝ} {a' b' U' τ : ℝ} (ha : HasDerivAt a a' τ)
    (hb : HasDerivAt b b' τ) (hU : HasDerivAt U U' τ) (m2 m3 : ℕ) :
    HasDerivAt (fun y => JdU m2 m3 (a y) (b y) (U y))
      (JaU m2 m3 (a τ) (b τ) (U τ) * a' + JbU m2 m3 (a τ) (b τ) (U τ) * b' +
        JUU m2 m3 (a τ) (b τ) (U τ) * U') τ := by
  have h1 := hasDerivAt_sum_triple (s := Finset.range (max m2 m3)) (f := dpw)
    (g := fun k => ptail (m2 - k)) (h := fun k => ptail (m3 - k)) (fun k x => hasDerivAt_dpw k x)
    (fun k x => hasDerivAt_ptail (m2 - k) x) (fun k x => hasDerivAt_ptail (m3 - k) x) ha hb hU
  have h2 := (hasDerivAt_dtail (max m2 m3) (U τ)).comp τ hU
  have h : HasDerivAt (fun y => JdU m2 m3 (a y) (b y) (U y)) _ τ := h1.add h2
  refine h.congr_deriv ?_
  unfold JaU JbU JUU
  ring

/-- **The second derivative of `J` along a curve of means**: the derivative of the first-derivative
expression of `hasDerivAt_Jexp_comp`, for curves `a, b, U` with velocities `a₁, b₁, U₁` that are
themselves differentiable at `τ` (accelerations `a₂, b₂, U₂`). -/
theorem hasDerivAt_Jexp_comp_two {a b U a1 b1 U1 : ℝ → ℝ} {a2 b2 U2 τ : ℝ}
    (ha : HasDerivAt a (a1 τ) τ) (hb : HasDerivAt b (b1 τ) τ) (hU : HasDerivAt U (U1 τ) τ)
    (ha1 : HasDerivAt a1 a2 τ) (hb1 : HasDerivAt b1 b2 τ) (hU1 : HasDerivAt U1 U2 τ) (m2 m3 : ℕ) :
    HasDerivAt (fun y => Jda m2 m3 (a y) (b y) (U y) * a1 y + Jdb m2 m3 (a y) (b y) (U y) * b1 y +
        JdU m2 m3 (a y) (b y) (U y) * U1 y)
      ((Jaa m2 m3 (a τ) (b τ) (U τ) * a1 τ + Jab m2 m3 (a τ) (b τ) (U τ) * b1 τ +
          JaU m2 m3 (a τ) (b τ) (U τ) * U1 τ) * a1 τ + Jda m2 m3 (a τ) (b τ) (U τ) * a2 +
        ((Jab m2 m3 (a τ) (b τ) (U τ) * a1 τ + Jbb m2 m3 (a τ) (b τ) (U τ) * b1 τ +
          JbU m2 m3 (a τ) (b τ) (U τ) * U1 τ) * b1 τ + Jdb m2 m3 (a τ) (b τ) (U τ) * b2) +
        ((JaU m2 m3 (a τ) (b τ) (U τ) * a1 τ + JbU m2 m3 (a τ) (b τ) (U τ) * b1 τ +
          JUU m2 m3 (a τ) (b τ) (U τ) * U1 τ) * U1 τ + JdU m2 m3 (a τ) (b τ) (U τ) * U2)) τ :=
  (((hasDerivAt_Jda_comp ha hb hU m2 m3).mul ha1).add
    ((hasDerivAt_Jdb_comp ha hb hU m2 m3).mul hb1)).add
    ((hasDerivAt_JdU_comp ha hb hU m2 m3).mul hU1)

/-! ## `v_ab`: Möbius coefficients of `J` -/

/-- The derivative of a Möbius coefficient is the Möbius coefficient of the derivatives. -/
theorem hasDerivAt_mob_comp {F : ℝ → ℕ → ℕ → ℝ} {F' : ℕ → ℕ → ℝ} {τ : ℝ}
    (hF : ∀ n2 n3, HasDerivAt (fun y => F y n2 n3) (F' n2 n3) τ) (n2 n3 : ℕ) (e2 e3 : Bool) :
    HasDerivAt (fun y => mob (F y) n2 n3 e2 e3) (mob F' n2 n3 e2 e3) τ := by
  cases e2 <;> cases e3
  · exact hF n2 n3
  · exact (hF n2 (n3 + 1)).sub (hF n2 n3)
  · exact (hF (n2 + 1) n3).sub (hF n2 n3)
  · exact (((hF (n2 + 1) (n3 + 1)).sub (hF (n2 + 1) n3)).sub (hF n2 (n3 + 1))).add (hF n2 n3)

/-- `J(n₂, n₃)` of `Jg` (threshold `3`) as a function of the three means. -/
def JexpN (n2 n3 : ℕ) (a b U : ℝ) : ℝ := Jexp (3 - n2) (3 - n3) a b U

/-- `v_ab` as a function of the three means: `vab = vexp (k₂' + i₂) (k₃' + i₃)` at the atom
areas. -/
def vexp (n2 n3 : ℕ) (a b U : ℝ) (e2 e3 : Bool) : ℝ :=
  mob (fun m2 m3 => JexpN m2 m3 a b U) n2 n3 e2 e3

/-- **The derivative of `v_ab` along a curve of means.** -/
theorem hasDerivAt_vexp_comp {a b U : ℝ → ℝ} {a' b' U' τ : ℝ} (ha : HasDerivAt a a' τ)
    (hb : HasDerivAt b b' τ) (hU : HasDerivAt U U' τ) (n2 n3 : ℕ) (e2 e3 : Bool) :
    HasDerivAt (fun y => vexp n2 n3 (a y) (b y) (U y) e2 e3)
      (mob (fun m2 m3 => Jda (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * a' +
        Jdb (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * b' +
        JdU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * U') n2 n3 e2 e3) τ :=
  hasDerivAt_mob_comp (F := fun y m2 m3 => JexpN m2 m3 (a y) (b y) (U y))
    (fun m2 m3 => hasDerivAt_Jexp_comp ha hb hU _ _) n2 n3 e2 e3

/-- **The second derivative of `v_ab` along a curve of means**: the derivative of the expression of
`hasDerivAt_vexp_comp` with velocities `a₁, b₁, U₁` in place of `a', b', U'`. -/
theorem hasDerivAt_vexp_comp_two {a b U a1 b1 U1 : ℝ → ℝ} {a2 b2 U2 τ : ℝ}
    (ha : HasDerivAt a (a1 τ) τ) (hb : HasDerivAt b (b1 τ) τ) (hU : HasDerivAt U (U1 τ) τ)
    (ha1 : HasDerivAt a1 a2 τ) (hb1 : HasDerivAt b1 b2 τ) (hU1 : HasDerivAt U1 U2 τ)
    (n2 n3 : ℕ) (e2 e3 : Bool) :
    HasDerivAt (fun y => mob (fun m2 m3 => Jda (3 - m2) (3 - m3) (a y) (b y) (U y) * a1 y +
        Jdb (3 - m2) (3 - m3) (a y) (b y) (U y) * b1 y +
        JdU (3 - m2) (3 - m3) (a y) (b y) (U y) * U1 y) n2 n3 e2 e3)
      (mob (fun m2 m3 =>
        (Jaa (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * a1 τ + Jab (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * b1 τ +
            JaU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * U1 τ) * a1 τ +
          Jda (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * a2 +
        ((Jab (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * a1 τ + Jbb (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * b1 τ +
            JbU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * U1 τ) * b1 τ +
          Jdb (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * b2) +
        ((JaU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * a1 τ + JbU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * b1 τ +
            JUU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * U1 τ) * U1 τ +
          JdU (3 - m2) (3 - m3) (a τ) (b τ) (U τ) * U2)) n2 n3 e2 e3) τ :=
  hasDerivAt_mob_comp
    (F := fun y m2 m3 => Jda (3 - m2) (3 - m3) (a y) (b y) (U y) * a1 y +
        Jdb (3 - m2) (3 - m3) (a y) (b y) (U y) * b1 y +
        JdU (3 - m2) (3 - m3) (a y) (b y) (U y) * U1 y)
    (fun m2 m3 => hasDerivAt_Jexp_comp_two ha hb hU ha1 hb1 hU1 _ _) n2 n3 e2 e3

/-- `vexp` is `C^n` in the three means. -/
theorem contDiff_vexp (n2 n3 : ℕ) (e2 e3 : Bool) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun p : ℝ × ℝ × ℝ => vexp n2 n3 p.1 p.2.1 p.2.2 e2 e3 := by
  have hJ : ∀ m2 m3, ContDiff ℝ n fun p : ℝ × ℝ × ℝ => JexpN m2 m3 p.1 p.2.1 p.2.2 :=
    fun m2 m3 => contDiff_Jexp _ _
  unfold vexp
  cases e2 <;> cases e3
  · exact hJ _ _
  · exact (hJ _ _).sub (hJ _ _)
  · exact (hJ _ _).sub (hJ _ _)
  · exact (((hJ _ _).sub (hJ _ _)).sub (hJ _ _)).add (hJ _ _)

end Gap2

end

end TSPConstantL2
