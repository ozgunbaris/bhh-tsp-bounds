/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Cert.TriUnivPolar

/-!
# G12 (iii), code 5: the derivative of `|B(o + s v, r + s r') ∩ K|` at `s = 0`

**`hasDerivAt_area_move`**: if for almost every `φ` the indicator of `K` is constant along the ray
`o + ρ e(φ)` near `ρ = r`, then
`d/ds |B(o + s v, r + s r') ∩ K| = ∫_{(-π, π)} 1_K(o + r e(φ)) r (v · e(φ) + r') dφ` at `s = 0`.
The proof differentiates the ray integral `∫ secH(φ, R_s(φ)) dφ` under the integral sign
(`hasDerivAt_integral_of_dominated_loc_of_lip`): `R_s(φ) = s v·e + √((r + s r')² - s² (v×e)²)` is
Lipschitz in `s` uniformly in `φ`, and `secH(φ, ·)` is Lipschitz with constant `max R`.
-/

open MeasureTheory Set Filter Topology intervalIntegral
open scoped ENNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

namespace T3

/-- The exit distance from `o` of the ray `o + ρ e(φ)` in the disc `B(o + s v, r + s r')`. -/
def radS (v : Pt) (r r' s φ : ℝ) : ℝ := s * rayP v φ + √((r + s * r') ^ 2 - s ^ 2 * rayS v φ ^ 2)

theorem radR_move (o v : Pt) (r r' s φ : ℝ) :
    radR (o.1 - (o.1 + s * v.1), o.2 - (o.2 + s * v.2)) (r + s * r') φ = radS v r r' s φ := by
  simp only [radR, rayP, rayS, radS]
  congr 1
  · ring
  · congr 1; ring

theorem radS_zero (v : Pt) {r : ℝ} (hr : 0 < r) (r' φ : ℝ) : radS v r r' 0 φ = r := by
  simp only [radS, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_zero, zero_add]
  exact Real.sqrt_sq hr.le

/-- `N = |v₁| + |v₂| + |r'| + 1`. -/
def nrm (v : Pt) (r' : ℝ) : ℝ := |v.1| + |v.2| + |r'| + 1

theorem one_le_nrm (v : Pt) (r' : ℝ) : 1 ≤ nrm v r' := by
  unfold nrm; linarith [abs_nonneg v.1, abs_nonneg v.2, abs_nonneg r']

theorem abs_rayP_le (v : Pt) (φ : ℝ) : |rayP v φ| ≤ |v.1| + |v.2| := by
  unfold rayP
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one φ))

theorem abs_rayS_le (v : Pt) (φ : ℝ) : |rayS v φ| ≤ |v.1| + |v.2| := by
  unfold rayS
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one φ))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one φ))

/-- The bounds for `|s| N ≤ r/4`. -/
theorem small_facts (v : Pt) {r r' s : ℝ} (hr : 0 < r) (hs : |s| * nrm v r' ≤ r / 4) :
    |s| * |r'| ≤ r / 4 ∧ |s| * (|v.1| + |v.2|) ≤ r / 4 ∧ 3 * r / 4 ≤ r + s * r' := by
  have ha := abs_nonneg s
  have h1 := mul_nonneg ha (abs_nonneg v.1)
  have h2 := mul_nonneg ha (abs_nonneg v.2)
  have h3 := mul_nonneg ha (abs_nonneg r')
  unfold nrm at hs
  have hb1 : |s| * |r'| ≤ r / 4 := by nlinarith
  refine ⟨hb1, by nlinarith, ?_⟩
  have := neg_abs_le (s * r')
  rw [abs_mul] at this
  linarith

theorem small_inside (v : Pt) {r r' s : ℝ} (hr : 0 < r) (hs : |s| * nrm v r' ≤ r / 4) :
    s ^ 2 * (v.1 ^ 2 + v.2 ^ 2) < (r + s * r') ^ 2 := by
  obtain ⟨-, hb2, h3⟩ := small_facts v hr hs
  have ha := abs_nonneg s
  have e : s ^ 2 * (v.1 ^ 2 + v.2 ^ 2) = (|s| * |v.1|) ^ 2 + (|s| * |v.2|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]; ring
  have h4 : (|s| * |v.1|) ^ 2 + (|s| * |v.2|) ^ 2 ≤ (|s| * (|v.1| + |v.2|)) ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg ha (abs_nonneg v.1)) (mul_nonneg ha (abs_nonneg v.2))]
  have h5 : (|s| * (|v.1| + |v.2|)) ^ 2 ≤ (r / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hb2 2
  have h6 : (3 * r / 4) ^ 2 ≤ (r + s * r') ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  nlinarith

theorem small_q (v : Pt) {r r' s : ℝ} (hr : 0 < r) (hs : |s| * nrm v r' ≤ r / 4) (φ : ℝ) :
    r ^ 2 / 2 ≤ (r + s * r') ^ 2 - s ^ 2 * rayS v φ ^ 2 := by
  obtain ⟨-, hb2, h3⟩ := small_facts v hr hs
  have ha := abs_nonneg s
  have e : s ^ 2 * rayS v φ ^ 2 = (|s| * |rayS v φ|) ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
  have h5 : (|s| * |rayS v φ|) ^ 2 ≤ (r / 4) ^ 2 :=
    pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_left (abs_rayS_le v φ) ha).trans hb2) 2
  have h6 : (3 * r / 4) ^ 2 ≤ (r + s * r') ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  rw [e]
  nlinarith

theorem radS_pos (v : Pt) {r r' s : ℝ} (hr : 0 < r) (hs : |s| * nrm v r' ≤ r / 4) (φ : ℝ) :
    0 < radS v r r' s φ := by
  have hin := small_inside v hr hs
  have hPS := rayP_sq_add_rayS_sq v φ
  have hq : (s * rayP v φ) ^ 2 < (r + s * r') ^ 2 - s ^ 2 * rayS v φ ^ 2 := by
    rw [mul_pow]; nlinarith
  have h1 : |s * rayP v φ| < √((r + s * r') ^ 2 - s ^ 2 * rayS v φ ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hq
  unfold radS
  linarith [neg_abs_le (s * rayP v φ)]

theorem radS_le (v : Pt) {r r' s : ℝ} (hr : 0 < r) (hs : |s| * nrm v r' ≤ r / 4) (φ : ℝ) :
    radS v r r' s φ ≤ 2 * r := by
  obtain ⟨hb1, hb2, h3⟩ := small_facts v hr hs
  have hP : s * rayP v φ ≤ r / 4 := by
    have := le_abs_self (s * rayP v φ)
    rw [abs_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left (abs_rayP_le v φ) (abs_nonneg s)]
  have hq : √((r + s * r') ^ 2 - s ^ 2 * rayS v φ ^ 2) ≤ r + s * r' := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg s, sq_nonneg (rayS v φ), mul_nonneg (sq_nonneg s) (sq_nonneg (rayS v φ))]
  have h4 : s * r' ≤ r / 4 := by
    have := le_abs_self (s * r'); rw [abs_mul] at this; linarith
  unfold radS
  linarith

theorem abs_sqrt_sub_mul_le {a b r : ℝ} (hr : 0 < r) (ha : r ^ 2 ≤ 4 * a) (hb : r ^ 2 ≤ 4 * b) :
    |√a - √b| * r ≤ |a - b| := by
  have ha0 : 0 ≤ a := by nlinarith
  have hb0 : 0 ≤ b := by nlinarith
  have hsa : r / 2 ≤ √a := by
    have := Real.sqrt_le_sqrt (show (r / 2) ^ 2 ≤ a by nlinarith)
    rwa [Real.sqrt_sq (by positivity)] at this
  have hsb : r / 2 ≤ √b := by
    have := Real.sqrt_le_sqrt (show (r / 2) ^ 2 ≤ b by nlinarith)
    rwa [Real.sqrt_sq (by positivity)] at this
  have e : a - b = (√a - √b) * (√a + √b) := by
    rw [show (√a - √b) * (√a + √b) = √a ^ 2 - √b ^ 2 by ring, Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  rw [e, abs_mul, abs_of_nonneg (by positivity : 0 ≤ √a + √b)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- **`R_s(φ)` is Lipschitz in `s`** with constant `4N` for `|s| N, |t| N ≤ r/4`. -/
theorem radS_lip (v : Pt) {r r' s t : ℝ} (hr : 0 < r) (hs : |s| * nrm v r' ≤ r / 4)
    (ht : |t| * nrm v r' ≤ r / 4) (φ : ℝ) :
    |radS v r r' s φ - radS v r r' t φ| ≤ 4 * nrm v r' * |s - t| := by
  have hN1 := one_le_nrm v r'
  have hqs := small_q v hr hs φ
  have hqt := small_q v hr ht φ
  have hS : |rayS v φ| ≤ |v.1| + |v.2| := abs_rayS_le v φ
  have hP0 := abs_rayP_le v φ
  set N := nrm v r' with hN
  set P := rayP v φ
  set S := rayS v φ
  have hsq := abs_sqrt_sub_mul_le hr (a := (r + s * r') ^ 2 - s ^ 2 * S ^ 2)
    (b := (r + t * r') ^ 2 - t ^ 2 * S ^ 2) (by nlinarith [sq_nonneg r]) (by nlinarith [sq_nonneg r])
  have hdiff : ((r + s * r') ^ 2 - s ^ 2 * S ^ 2) - ((r + t * r') ^ 2 - t ^ 2 * S ^ 2) =
      (s - t) * (2 * r * r' + (s + t) * (r' ^ 2 - S ^ 2)) := by ring
  have hPb : |P| ≤ N := by
    rw [hN]; unfold nrm; linarith [abs_nonneg r']
  have hr' : |r'| ≤ N := by rw [hN]; unfold nrm; linarith [abs_nonneg v.1, abs_nonneg v.2]
  have hRS : r' ^ 2 + S ^ 2 ≤ N ^ 2 := by
    have h1 : |r'| + |S| ≤ N := by rw [hN]; unfold nrm; linarith
    have h2 : r' ^ 2 + S ^ 2 ≤ (|r'| + |S|) ^ 2 := by
      rw [add_sq, sq_abs, sq_abs]; nlinarith [abs_nonneg r', abs_nonneg S]
    nlinarith [abs_nonneg r', abs_nonneg S]
  have hst : (|s| + |t|) * N ≤ r / 2 := by linarith
  have hB : |2 * r * r' + (s + t) * (r' ^ 2 - S ^ 2)| ≤ 3 * r * N := by
    refine (abs_add_le _ _).trans ?_
    have h1 : |2 * r * r'| ≤ 2 * r * N := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * r)]
      exact mul_le_mul_of_nonneg_left hr' (by positivity)
    have h2 : |(s + t) * (r' ^ 2 - S ^ 2)| ≤ r * N / 2 := by
      rw [abs_mul]
      have h3 : |r' ^ 2 - S ^ 2| ≤ N ^ 2 := by
        rw [abs_le]; constructor <;> nlinarith [sq_nonneg r', sq_nonneg S]
      have h4 : |s + t| ≤ |s| + |t| := abs_add_le s t
      calc |s + t| * |r' ^ 2 - S ^ 2| ≤ (|s| + |t|) * N ^ 2 :=
            mul_le_mul h4 h3 (abs_nonneg _) (by positivity)
        _ = ((|s| + |t|) * N) * N := by ring
        _ ≤ r / 2 * N := mul_le_mul_of_nonneg_right hst (by linarith)
        _ = r * N / 2 := by ring
    have hrN : 0 ≤ r * N := mul_nonneg hr.le (by linarith)
    linarith
  have hsq' : |√((r + s * r') ^ 2 - s ^ 2 * S ^ 2) - √((r + t * r') ^ 2 - t ^ 2 * S ^ 2)| ≤
      3 * N * |s - t| := by
    rw [hdiff, abs_mul] at hsq
    have h5 : |s - t| * |2 * r * r' + (s + t) * (r' ^ 2 - S ^ 2)| ≤ |s - t| * (3 * r * N) :=
      mul_le_mul_of_nonneg_left hB (abs_nonneg _)
    have h6 : |√((r + s * r') ^ 2 - s ^ 2 * S ^ 2) - √((r + t * r') ^ 2 - t ^ 2 * S ^ 2)| * r ≤
        (3 * N * |s - t|) * r := by nlinarith
    exact le_of_mul_le_mul_right h6 hr
  have hlin : |s * P - t * P| ≤ N * |s - t| := by
    rw [← sub_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right hPb (abs_nonneg _)
  unfold radS
  have e : s * P + √((r + s * r') ^ 2 - s ^ 2 * S ^ 2) -
      (t * P + √((r + t * r') ^ 2 - t ^ 2 * S ^ 2)) =
      (s * P - t * P) + (√((r + s * r') ^ 2 - s ^ 2 * S ^ 2) -
        √((r + t * r') ^ 2 - t ^ 2 * S ^ 2)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith

/-- `d/ds R_s(φ) = v·e(φ) + r'` at `s = 0`. -/
theorem hasDerivAt_radS (v : Pt) {r : ℝ} (hr : 0 < r) (r' φ : ℝ) :
    HasDerivAt (fun s => radS v r r' s φ) (rayP v φ + r') 0 := by
  have hq : HasDerivAt (fun s : ℝ => (r + s * r') ^ 2 - s ^ 2 * rayS v φ ^ 2) (2 * r * r') 0 := by
    have := ((((hasDerivAt_id' (x := (0 : ℝ))).mul_const r').const_add r).pow 2).sub
      (((hasDerivAt_id' (x := (0 : ℝ))).pow 2).mul_const (rayS v φ ^ 2))
    convert this using 1
    norm_num
  have hne : (r + 0 * r') ^ 2 - 0 ^ 2 * rayS v φ ^ 2 ≠ 0 := by
    norm_num; exact hr.ne'
  have := ((hasDerivAt_id' (x := (0 : ℝ))).mul_const (rayP v φ)).add (hq.sqrt hne)
  unfold radS
  convert this using 1
  have hs : √((r + 0 * r') ^ 2 - 0 ^ 2 * rayS v φ ^ 2) = r := by
    norm_num; exact Real.sqrt_sq hr.le
  rw [hs]
  field_simp

/-- **The derivative of `|B(o + s v, r + s r') ∩ K|` at `s = 0`.** -/
theorem hasDerivAt_area_move {K : Set Pt} (hK : MeasurableSet K) (o v : Pt) {r : ℝ} (hr : 0 < r)
    (r' : ℝ)
    (hKe : ∀ᵐ φ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      ∀ᶠ ρ in 𝓝 r, K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) = K.indicator 1 (rayPt o r φ)) :
    HasDerivAt (fun s => area (cdisk (o.1 + s * v.1, o.2 + s * v.2) (r + s * r') ∩ K))
      (∫ φ in Ioo (-Real.pi) Real.pi, K.indicator 1 (rayPt o r φ) * r * (rayP v φ + r')) 0 := by
  set N := nrm v r' with hNdef
  have hN1 := one_le_nrm v r'
  set δ := r / (4 * N) with hδdef
  have hδ : 0 < δ := by positivity
  have hsmall : ∀ s ∈ Metric.ball (0 : ℝ) δ, |s| * N ≤ r / 4 := by
    intro s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have : |s| * N ≤ δ * N := mul_le_mul_of_nonneg_right hs.le (by linarith)
    rw [hδdef, div_mul_eq_mul_div, mul_comm 4 N, ← div_div, mul_div_assoc,
      div_self (by linarith : N ≠ 0), mul_one] at this
    exact this
  set Sset : ℝ → Set Pt := fun s => cdisk (o.1 + s * v.1, o.2 + s * v.2) (r + s * r') ∩ K
    with hSset
  have hSm : ∀ s, MeasurableSet (Sset s) := fun s => (measurableSet_cdisk' _ _).inter hK
  set F : ℝ → ℝ → ℝ := fun s φ =>
    ∫ ρ in Ioi (0 : ℝ), (Sset s).indicator 1 (rayPt o ρ φ) * ρ with hFdef
  have hA : ∀ s, area (Sset s) = ∫ φ in Ioo (-Real.pi) Real.pi, F s φ := by
    intro s
    refine area_eq_polar (hSm s) o
      (M := (r + s * r') + euclidDist (o.1 + s * v.1, o.2 + s * v.2) o) fun q hq => ?_
    have h1 : euclidDist q (o.1 + s * v.1, o.2 + s * v.2) ≤ r + s * r' := hq.1
    have := BHHBounds.euclidDist_triangle q (o.1 + s * v.1, o.2 + s * v.2) o
    linarith
  have hFe : ∀ s ∈ Metric.ball (0 : ℝ) δ, ∀ φ, F s φ = secH K o φ (radS v r r' s φ) := by
    intro s hs φ
    have h0 := hsmall s hs
    obtain ⟨-, -, h3⟩ := small_facts v hr h0
    have hin : (o.1 - (o.1 + s * v.1)) ^ 2 + (o.2 - (o.2 + s * v.2)) ^ 2 < (r + s * r') ^ 2 := by
      have e : (o.1 - (o.1 + s * v.1)) ^ 2 + (o.2 - (o.2 + s * v.2)) ^ 2 =
          s ^ 2 * (v.1 ^ 2 + v.2 ^ 2) := by ring
      rw [e]; exact small_inside v hr h0
    have := inner_disc_inter (K := K) o (o.1 + s * v.1, o.2 + s * v.2) (by linarith) hin φ
    rw [radR_move] at this
    exact this
  have hFm : ∀ s, StronglyMeasurable (F s) := by
    intro s
    have hm : Measurable fun p : ℝ × ℝ => (Sset s).indicator (1 : Pt → ℝ) (rayPt o p.2 p.1) * p.2 := by
      refine ((measurable_one.indicator (hSm s)).comp ?_).mul measurable_snd
      unfold rayPt
      fun_prop
    exact hm.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0 : ℝ)))
  have hball : Metric.ball (0 : ℝ) δ ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hδ
  have h0ball : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have hint0 : Integrable (F 0) (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    refine Integrable.mono' (integrable_const (r * r)) (hFm 0).aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ => ?_)
    rw [hFe 0 h0ball φ, radS_zero v hr, Real.norm_eq_abs]
    have := abs_secH_sub_le hK o φ (R1 := r) (R2 := 0) (M := r) hr.le le_rfl le_rfl hr.le
    have e : secH K o φ 0 = 0 := by unfold secH; exact intervalIntegral.integral_same
    rwa [e, sub_zero, sub_zero, abs_of_pos hr] at this
  have hF'm : AEStronglyMeasurable
      (fun φ => K.indicator (1 : Pt → ℝ) (rayPt o r φ) * r * (rayP v φ + r'))
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    refine Measurable.aestronglyMeasurable ?_
    refine (((measurable_one.indicator hK).comp ?_).mul_const r).mul ?_
    · unfold rayPt; fun_prop
    · unfold rayP; fun_prop
  have hlip : ∀ᵐ φ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      LipschitzOnWith (Real.nnabs (8 * r * N)) (F · φ) (Metric.ball (0 : ℝ) δ) := by
    refine Filter.Eventually.of_forall fun φ => LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_
    rw [hFe s hs φ, hFe t ht φ, Real.dist_eq, Real.dist_eq, Real.coe_nnabs,
      abs_of_pos (by positivity : (0 : ℝ) < 8 * r * N)]
    have hs' := hsmall s hs
    have ht' := hsmall t ht
    have h1 := abs_secH_sub_le hK o φ (M := 2 * r) (radS_pos v hr hs' φ).le (radS_le v hr hs' φ)
      (radS_pos v hr ht' φ).le (radS_le v hr ht' φ)
    have h2 := radS_lip v hr hs' ht' φ
    calc |secH K o φ (radS v r r' s φ) - secH K o φ (radS v r r' t φ)|
        ≤ 2 * r * |radS v r r' s φ - radS v r r' t φ| := h1
      _ ≤ 2 * r * (4 * N * |s - t|) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * r * N * |s - t| := by ring
  have hdiff : ∀ᵐ φ ∂(volume.restrict (Ioo (-Real.pi) Real.pi)),
      HasDerivAt (F · φ) (K.indicator (1 : Pt → ℝ) (rayPt o r φ) * r * (rayP v φ + r')) 0 := by
    filter_upwards [hKe] with φ hφ
    have hc : ContinuousAt (fun ρ => K.indicator (1 : Pt → ℝ) (rayPt o ρ φ) * ρ) r := by
      have h1 : ContinuousAt (fun ρ => K.indicator (1 : Pt → ℝ) (rayPt o ρ φ)) r :=
        continuousAt_const.congr (hφ.mono fun ρ h => h.symm)
      exact h1.mul continuousAt_id
    have hH : HasDerivAt (secH K o φ) (K.indicator (1 : Pt → ℝ) (rayPt o r φ) * r) r :=
      intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_secH_integrand hK o φ 0 r)
        (measurable_secH_integrand hK o φ).stronglyMeasurable.stronglyMeasurableAtFilter hc
    have hc2 := hH.comp_of_eq 0 (hasDerivAt_radS v hr r' φ) (radS_zero v hr r' φ).symm
    refine hc2.congr_of_eventuallyEq ?_
    filter_upwards [hball] with s hs
    exact hFe s hs φ
  have hmain := hasDerivAt_integral_of_dominated_loc_of_lip hball
    (Filter.Eventually.of_forall fun s => (hFm s).aestronglyMeasurable) hint0 hF'm hlip
    (integrable_const _) hdiff
  exact hmain.2.congr_of_eventuallyEq (Filter.Eventually.of_forall hA)

end T3

end Gap2

end

end TSPConstantL2
