/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Prob.Sample
import TSPConstant.Prob.Marked
import TSPConstant.Prob.Tail
import TSPConstant.Prob.Plane.Polar
import TSPConstant.Terms.First.LayerCake
import TSPConstant.Terms.First.Void

/-!
# The first term: the mean of `d₃`

Frozen statement (BLUEPRINT.md Section 5.4, AP:891-894), owned by WP-T1: `E[d₃] → 15/16` per point
(Theorem 4.1 `thm:bound`, paper:538-540).

Proof (Theorem 4.1, Step 2, paper:535-540; `arch_probability.md` Section 5.1):

1. symmetry and translation: `le_liminf_tuples` of `Prob/Marked` with `k = 0` and the functional
   `WP_T1.F1 n x t = d₃(x (t 0))`, whose sum over the tuples of one index is `∑ᵢ d₃(xᵢ)`
   (`WP_T1.sum_F1`), reduces the lower limit of the mean per point to the lower limits of the
   means of `d₃` at the origin of the samples of `m + 1` points whose first point is the origin
   (the Mecke formula `eq:mecke` with one point and translation invariance, paper:536);
2. the law: in these samples `P(d₃(o) > s) = P(Bin(m, ballProb (m + 1) s) ≤ 2)` for `m ≥ 3`
   (`torPi_third_marked_zero_gt` of `Prob/Tail`), with the Poisson limit
   `e^{-πs²}(1 + πs² + π²s⁴/2)` of paper:538 (`WP_T1.tendsto_torPi_third_marked_zero_gt`);
3. the layer-cake formula `E d₃(o) = ∫_0^∞ P(d₃(o) > s) ds` and Fatou's lemma in the level `s`
   (`WP_T1.le_liminf_lintegral_ofReal` of `Terms/First/LayerCake`);
4. the three Gaussian moments `∫_0^∞ e^{-πs²}(1 + πs² + π²s⁴/2) ds = 1/2 + 1/4 + 3/16 = 15/16`
   (paper:540), from the size integrals `I₁(π, 0) = 1`, `I₃(π, 0) = 1/(2π)` and
   `I₅(π, 0) = 3/(4π²)` (`Ip_add_two` of `Prob/Plane/Polar` and the Gaussian integral).

The helper modules `Terms/First/LayerCake` (the layer-cake step, Fatou's lemma and dominated
convergence in the level variable) and `Terms/First/Void` (void probabilities of disks on the
torus, Poisson limits of count events on torus images) are for the other term packages too. All
helpers are in the namespace `TSPConstant.WP_T1`.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt)

variable {κ c : ℝ}

namespace WP_T1

/-! ### The functional of the first term and its symmetries -/

/-- The first-term functional on the tuples of one index: `d₃` at the index of the tuple. -/
def F1 (n : ℕ) (x : Fin n → Tor) (t : Tuple 0 n) : ℝ≥0∞ := ENNReal.ofReal (third (Dn x) (t 0))

/-- `hperm` of `le_liminf_tuples`: `d₃` is a function of the values of the distances. -/
theorem F1_perm : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 0 n),
    F1 n (x ∘ σ) t = F1 n x (t.trans σ.toEmbedding) := by
  intro n x σ t
  simp only [F1, third_Dn_comp_perm]
  rfl

/-- `htrans` of `le_liminf_tuples`: torus distances are invariant under common translations. -/
theorem F1_trans : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple 0 n),
    F1 n (fun i => x i + a) t = F1 n x t := by
  intro n x a t
  simp only [F1, Dn_add_const]

/-- `hmeas` of `le_liminf_tuples`. -/
theorem F1_meas : ∀ n (t : Tuple 0 n), Measurable fun x => F1 n x t := fun _ t =>
  ENNReal.measurable_ofReal.comp (measurable_third_Dn (t 0))

/-- The sum of `F1` over the tuples of one index is the sum of `d₃` over the points. -/
theorem sum_F1 {n : ℕ} (x : Fin n → Tor) :
    ∑ t : Tuple 0 n, F1 n x t = ENNReal.ofReal (∑ i, third (Dn x) i) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => third_Dn_nonneg x i]
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  refine Fintype.sum_equiv Equiv.embeddingUnique _ _ fun t => ?_
  have h0 : (Equiv.embeddingUnique t : Fin n) = t 0 := by
    simp only [Equiv.embeddingUnique, Equiv.coe_fn_mk]
    exact congrArg t (Subsingleton.elim _ _)
  rw [h0]
  rfl

/-! ### The Poisson tail of `d₃` and its integral -/

/-- The Poisson value `P(d₃(o) > s) = e^{-πs²}(1 + πs² + π²s⁴/2)` (Theorem 4.1, Step 2,
paper:538), the limit of `tendsto_binTail_ballProb`. -/
def thirdTail (s : ℝ) : ℝ :=
  Real.exp (-(Real.pi * s ^ 2)) * (1 + Real.pi * s ^ 2 + Real.pi ^ 2 * s ^ 4 / 2)

theorem thirdTail_nonneg (s : ℝ) : 0 ≤ thirdTail s := by
  unfold thirdTail
  positivity

/-- `thirdTail` as a combination of the integrands `s^j e^{-s²π}` of the size integrals. -/
theorem thirdTail_eq (s : ℝ) : thirdTail s = s ^ 0 * Real.exp (-(s ^ 2 * Real.pi)) +
    Real.pi * (s ^ 2 * Real.exp (-(s ^ 2 * Real.pi))) +
    Real.pi ^ 2 / 2 * (s ^ 4 * Real.exp (-(s ^ 2 * Real.pi))) := by
  unfold thirdTail
  rw [mul_comm Real.pi (s ^ 2)]
  ring

/-- `∫_{r₀}^∞ s^n e^{-s²U} ds = I_{n+1}(U, r₀)/2`, the definition of `Ip` read backwards. -/
theorem integral_pow_mul_exp_eq_Ip (n : ℕ) (U r0 : ℝ) :
    ∫ s in Ioi r0, s ^ n * Real.exp (-(s ^ 2 * U)) = Ip (n + 1) U r0 / 2 := by
  unfold Ip
  simp only [Nat.add_sub_cancel]
  ring

/-- `I₁(π, 0) = 2 ∫_0^∞ e^{-πs²} ds = 1`. -/
theorem Ip_one_pi : Ip 1 Real.pi 0 = 1 := by
  have hg := integral_gaussian_Ioi Real.pi
  rw [div_self Real.pi_pos.ne', Real.sqrt_one] at hg
  unfold Ip
  have h : ∫ r in Ioi (0 : ℝ), r ^ (1 - 1) * Real.exp (-(r ^ 2 * Real.pi)) =
      ∫ x in Ioi (0 : ℝ), Real.exp (-Real.pi * x ^ 2) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
    simp only [Nat.sub_self, pow_zero, one_mul]
    ring_nf
  rw [h, hg]
  norm_num

/-- `I₃(π, 0) = 1/(2π)`. -/
theorem Ip_three_pi : Ip 3 Real.pi 0 = 1 / (2 * Real.pi) := by
  have h := Ip_add_two 1 Real.pi_pos 0
  rw [Ip_one_pi] at h
  rw [show (3 : ℕ) = 1 + 2 from rfl, h]
  simp

/-- `I₅(π, 0) = 3/(4π²)`. -/
theorem Ip_five_pi : Ip 5 Real.pi 0 = 3 / (4 * Real.pi ^ 2) := by
  have h := Ip_add_two 3 Real.pi_pos 0
  rw [Ip_three_pi] at h
  rw [show (5 : ℕ) = 3 + 2 from rfl, h]
  have hπ := Real.pi_pos.ne'
  field_simp
  norm_num

theorem integrableOn_thirdTail : IntegrableOn thirdTail (Ioi 0) := by
  have hπ := Real.pi_pos
  have i0 := (integrable_pow_mul_exp_neg_sq 0 hπ).integrableOn (s := Ioi (0 : ℝ))
  have i2 := (integrable_pow_mul_exp_neg_sq 2 hπ).integrableOn (s := Ioi (0 : ℝ))
  have i4 := (integrable_pow_mul_exp_neg_sq 4 hπ).integrableOn (s := Ioi (0 : ℝ))
  have h := (i0.add (i2.const_mul Real.pi)).add (i4.const_mul (Real.pi ^ 2 / 2))
  refine h.congr_fun (fun s _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  rw [thirdTail_eq]

/-- **The three Gaussian moments** (Theorem 4.1, Step 2, paper:538-540):
`∫_0^∞ e^{-πs²}(1 + πs² + π²s⁴/2) ds = 1/2 + 1/4 + 3/16 = 15/16`. -/
theorem integral_thirdTail : ∫ s in Ioi (0 : ℝ), thirdTail s = 15 / 16 := by
  have hπ := Real.pi_pos
  have i0 := (integrable_pow_mul_exp_neg_sq 0 hπ).integrableOn (s := Ioi (0 : ℝ))
  have i2 := (integrable_pow_mul_exp_neg_sq 2 hπ).integrableOn (s := Ioi (0 : ℝ))
  have i4 := (integrable_pow_mul_exp_neg_sq 4 hπ).integrableOn (s := Ioi (0 : ℝ))
  simp_rw [thirdTail_eq]
  rw [integral_add ?_ (i4.const_mul _), integral_add i0 (i2.const_mul _),
    integral_const_mul, integral_const_mul, integral_pow_mul_exp_eq_Ip 0,
    integral_pow_mul_exp_eq_Ip 2, integral_pow_mul_exp_eq_Ip 4]
  · rw [show (0 + 1 : ℕ) = 1 from rfl, show (2 + 1 : ℕ) = 3 from rfl,
      show (4 + 1 : ℕ) = 5 from rfl, Ip_one_pi, Ip_three_pi, Ip_five_pi]
    field_simp
    norm_num
  · exact i0.add (i2.const_mul _)

/-- The lower-integral form: `∫_0^∞ P(d₃(o) > s) ds = 15/16` in the Poisson limit. -/
theorem lintegral_thirdTail :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (thirdTail s) = ENNReal.ofReal (15 / 16) := by
  rw [← integral_thirdTail, ofReal_integral_eq_lintegral_ofReal integrableOn_thirdTail
    (Eventually.of_forall thirdTail_nonneg)]

/-! ### The limit at the origin of the marked samples -/

/-- **The law of `d₃(o)` in the limit**: in the samples of `m + 1` points whose first point is the
origin, `P(d₃(o) > s) → e^{-πs²}(1 + πs² + π²s⁴/2)` for `s ≥ 0` (Theorem 4.1, Step 2,
paper:537-538). -/
theorem tendsto_torPi_third_marked_zero_gt (v : Fin 0 → Pt) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun m : ℕ =>
        torPi m {z | s < third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)}) atTop
      (𝓝 (ENNReal.ofReal (thirdTail s))) := by
  refine (ENNReal.tendsto_ofReal (tendsto_binTail_ballProb 0 hs)).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with m hm
  exact (torPi_third_marked_zero_gt m hm v s).symm

/-- The pointwise hypothesis `hφ` of `le_liminf_tuples` for `F1`: the lower limit of the means of
`d₃(o)` is at least `15/16`, by the layer-cake formula, Fatou's lemma in the level and the
Gaussian moments. -/
theorem le_liminf_lintegral_F1 (v : Fin 0 → Pt) :
    ENNReal.ofReal (15 / 16) ≤ liminf (fun m : ℕ =>
      ∫⁻ z, F1 (0 + m + 1) (marked (0 + m + 1) v z) (stdTuple 0 m) ∂torPi m) atTop := by
  rw [← lintegral_thirdTail]
  exact le_liminf_lintegral_ofReal torPi
    (f := fun m z => third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0))
    (fun _ _ => third_Dn_nonneg _ _)
    (fun m => ((measurable_third_Dn _).comp (WP_P6.measurable_marked (0 + m + 1) v)).aemeasurable)
    (fun s => ENNReal.ofReal (thirdTail s))
    (fun _ hs => (tendsto_torPi_third_marked_zero_gt v (le_of_lt hs)).liminf_eq.ge)

end WP_T1

/-- **Theorem 4.1** (`thm:bound`), the first term: the mean of `d₃` per point has lower limit at
least `15/16` (paper:538-540). Proof: `le_liminf_tuples` with `k = 0` and the functional
`WP_T1.F1`, whose pointwise hypothesis is `WP_T1.le_liminf_lintegral_F1`. -/
theorem le_liminf_first :
    ENNReal.ofReal (15 / 16) ≤
      liminf (fun n => perPoint n fun x => ∑ i, third (Dn x) i) atTop := by
  have h := le_liminf_tuples 0 WP_T1.F1 WP_T1.F1_perm WP_T1.F1_trans WP_T1.F1_meas
    (fun _ => ENNReal.ofReal (15 / 16)) WP_T1.le_liminf_lintegral_F1
  rw [WP_P3.lintegral_fin_zero] at h
  refine h.trans (le_of_eq ?_)
  simp only [perPoint, WP_T1.sum_F1]

end

end TSPConstant
