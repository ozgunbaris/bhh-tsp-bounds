/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2.Bonus

/-!
# G8: the `p₁` average with the coupling by regions (Lemma 3.6 of the proof note, DESIGN Lemma 6)

For fixed `(p₂, p₃)` and `t`, with `0 < κ < 1` and `r₂ > 0`:
`E_{p₁}[E[N_far 1{E₂E₃} | F]] ≤ ∑_{ab} (Ē v_ab · IQ_ab - v_ab(00) · K_ab)` (`p1Avg_farTerm_le`),
where the left side is `p1Avg r₂ (farTerm …)` of `Limit/Gap2.lean`.

The hypothesis `hbad` is the Harris bound of G7(b) in closed form,
`P(x bad, E₂, E₃ | F, x) ≤ Q(k₀ + 1{p₁ ∈ X}, A_x) J(e(x), i(p₁))` for `p₁ ∈ D₁`, `|x| > r₃`,
`x ∉ R₂ ∪ R₃`; `pBad23_le_Qf_mul_Jg` (file `HarrisBounds`) derives it from G7 and the two marginal
identities of the seven-atom model (G5).

Proof. Pointwise (`pBad23_le_farBd`): on `R₂ ∪ R₃` the integrand is `0` (G6); elsewhere
`Q(k₀ + χ) = Q(k₀) - χ dQ_{k₀}`, `J(e, i) ≥ J(e, 00)`, `χ dQ ≥ 0`, and `J(e, ·) = ∑_{ab ≤ e} v_ab(·)`
give `≤ farBd p₁ x = ∑_{ab} 1{x ∈ class ab} (Q(k₀) v_ab(i(p₁)) - χ dQ_{k₀} v_ab(00))`. `farBd` is
bounded, measurable and vanishes for `|x| ≥ (1 + κ) r₂/(1 - κ)` (outside `R₂`), so it is integrable on
`D₁ × {|x| > r₃}` (`integrable_farBd`); Tonelli-type monotonicity, Fubini and
`∫_{D₁} 1{p₁ ∈ X} = |D₁ ∩ X|` finish. No measurability of `pBad23` is needed.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace Gap2

/-- The pointwise bound of the far integrand, summed over the classes:
`∑_{ab} 1{x ∈ class ab} (Q(k₀, A_x) v_ab(i(p₁)) - 1{p₁ ∈ X} dQ_{k₀}(A_x) v_ab(00))`. -/
def farBd (κ c t : ℝ) (p2 p3 p1 x : Pt) : ℝ :=
  ∑ a : Bool, ∑ b : Bool, (cls κ c t p2 p3 a b).indicator (fun x =>
    Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1) (bit (gdisk κ c t (nrm p3) p3) p1) a b -
      (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        Dlt κ c t p2 p3 a b) x

section

variable (κ c t : ℝ) (p2 p3 : Pt)

/-! ## Classes -/

theorem pBad23_nonneg_of_atom (p1 x : Pt) : 0 ≤ pBad23 κ c t p1 p2 p3 x := by
  rw [pBad23_eq]; exact atomProb_nonneg _ _ _

theorem cls_subset_farSet (a b : Bool) : cls κ c t p2 p3 a b ⊆ farSet p3 := fun _ hx => hx.1

theorem measurableSet_cls (a b : Bool) : MeasurableSet (cls κ c t p2 p3 a b) := by
  have he : cls κ c t p2 p3 a b = farSet p3 ∩ (regR κ p2)ᶜ ∩ (regR κ p3)ᶜ ∩
      patSet (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b := by
    ext x
    simp only [cls, farSet, mem_inter_iff, mem_compl_iff, mem_setOf_eq, mem_patSet]
    tauto
  rw [he]
  exact (((measurableSet_farSet p3).inter (measurableSet_regR κ p2).compl).inter
    (measurableSet_regR κ p3).compl).inter
    (measurableSet_patSet (measurableSet_gdisk _ _ _ _ _) (measurableSet_gdisk _ _ _ _ _) a b)

/-- Classes are bounded: `x ∉ R₂` gives `|x| < (1 + κ) r₂/(1 - κ)`. -/
theorem cls_subset_cdisk {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) :
    cls κ c t p2 p3 a b ⊆ cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2) := by
  intro x hx
  have h := norm_lt_of_not_mem_regR hκ hx.2.1
  show nrm x ≤ (1 + κ) / (1 - κ) * nrm p2
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  linarith

theorem volume_cls_ne_top {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) :
    volume (cls κ c t p2 p3 a b) ≠ ∞ :=
  ne_top_of_le_ne_top (volume_cdisk_ne_top _ _) (measure_mono (cls_subset_cdisk c t p2 p3 hκ hκ1 a b))

theorem mem_cls_iff {x : Pt} (hx : nrm p3 < nrm x) (hR2 : x ∉ regR κ p2) (hR3 : x ∉ regR κ p3)
    (a b : Bool) :
    x ∈ cls κ c t p2 p3 a b ↔
      x ∈ patSet (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b := by
  rw [mem_patSet]
  exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2⟩, fun h => ⟨hx, hR2, hR3, h.1, h.2⟩⟩

/-! ## Measurability and bounds -/

theorem measurable_k0x : Measurable (k0x κ c t p2 p3) :=
  measurable_known_param [(0, 0), p2, p3] (fun x => gdisk κ c t (nrm p3) x)
    fun q _ => measurableSet_mem_gdisk κ c t (nrm p3) q

theorem measurable_Qx : Measurable fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := by
  show Measurable ((fun z : ℕ × ℝ => Qf z.1 z.2) ∘ fun x => (k0x κ c t p2 p3 x, Ax κ c t p3 x))
  exact measurable_Qf_uncurry.comp ((measurable_k0x κ c t p2 p3).prodMk (measurable_Ax κ c t p3))

theorem measurable_dQx : Measurable fun x => dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) := by
  show Measurable ((fun z : ℕ × ℝ => dQf z.1 z.2) ∘ fun x => (k0x κ c t p2 p3 x, Ax κ c t p3 x))
  exact measurable_dQf_uncurry.comp ((measurable_k0x κ c t p2 p3).prodMk (measurable_Ax κ c t p3))

theorem measurable_fcx : Measurable (fcx κ c t p2 p3) :=
  (measurable_area_D1_inter κ c t p2 p3).const_mul _

theorem measurable_bit_real {B : Set Pt} (hB : MeasurableSet B) :
    Measurable fun p => (bit B p : ℝ) := by
  simp_rw [bit_cast]
  exact measurable_one.indicator hB

theorem measurable_bit_pair :
    Measurable fun z : Pt × Pt => (bit (gdisk κ c t (nrm p3) z.2) z.1 : ℝ) := by
  classical
  have he : (fun z : Pt × Pt => (bit (gdisk κ c t (nrm p3) z.2) z.1 : ℝ)) =
      fun z => if z.1 ∈ gdisk κ c t (nrm p3) z.2 then (1 : ℝ) else 0 := by
    funext z
    rw [bit_cast, indicator_apply]
    rfl
  rw [he]
  exact Measurable.ite (measurableSet_mem_gdisk_pair κ c t (nrm p3)) measurable_const
    measurable_const

theorem measurable_vab_bits (a b : Bool) :
    Measurable fun p1 => vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
      (bit (gdisk κ c t (nrm p3) p3) p1) a b :=
  measurable_nat2 (fun i2 i3 => vab κ c t p2 p3 i2 i3 a b)
    (measurable_bit (measurableSet_gdisk _ _ _ _ _)) (measurable_bit (measurableSet_gdisk _ _ _ _ _))

theorem bit_real_nonneg (B : Set Pt) (p : Pt) : (0 : ℝ) ≤ bit B p := Nat.cast_nonneg _

theorem bit_real_le_one (B : Set Pt) (p : Pt) : (bit B p : ℝ) ≤ 1 := by
  exact_mod_cast bit_le_one B p

theorem abs_Qf_le (k : ℕ) (A : ℝ) : |Qf k A| ≤ 1 :=
  abs_le.2 ⟨by linarith [Qf_nonneg k A], Qf_le_one k A⟩

theorem abs_dQf_le (k : ℕ) (A : ℝ) : |dQf k A| ≤ 1 :=
  abs_le.2 ⟨by linarith [dQf_nonneg k A], dQf_le_one k A⟩

/-- One term of `farBd` is at most `8` in absolute value. -/
theorem abs_farTerm_le (p1 x : Pt) (a b : Bool) :
    |Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1) (bit (gdisk κ c t (nrm p3) p3) p1) a b -
      (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        Dlt κ c t p2 p3 a b| ≤ 8 := by
  have hQ := abs_Qf_le (k0x κ c t p2 p3 x) (Ax κ c t p3 x)
  have hv := abs_vab_le κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
    (bit (gdisk κ c t (nrm p3) p3) p1) a b
  have hχ : |(bit (gdisk κ c t (nrm p3) x) p1 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (bit_real_nonneg _ _)]; exact bit_real_le_one _ _
  have hd := abs_dQf_le (k0x κ c t p2 p3 x) (Ax κ c t p3 x)
  have hD := abs_Dlt_le κ c t p2 p3 a b
  have h1 : |Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
      vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1) (bit (gdisk κ c t (nrm p3) p3) p1) a b|
        ≤ 1 * 4 := by
    rw [abs_mul]; exact mul_le_mul hQ hv (abs_nonneg _) zero_le_one
  have h2 : |(bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
      Dlt κ c t p2 p3 a b| ≤ 1 * 1 * 4 := by
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul hχ hd (abs_nonneg _) zero_le_one) hD (abs_nonneg _)
      (by norm_num)
  calc _ ≤ _ := abs_sub _ _
    _ ≤ 1 * 4 + 1 * 1 * 4 := add_le_add h1 h2
    _ = 8 := by norm_num

theorem abs_farBd_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (p1 x : Pt) :
    |farBd κ c t p2 p3 p1 x| ≤ 32 * (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator 1 x := by
  have hterm : ∀ a b, |(cls κ c t p2 p3 a b).indicator (fun x =>
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1) (bit (gdisk κ c t (nrm p3) p3) p1) a b -
      (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        Dlt κ c t p2 p3 a b) x| ≤
      8 * (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator 1 x := by
    intro a b
    by_cases hx : x ∈ cls κ c t p2 p3 a b
    · rw [indicator_of_mem hx, indicator_of_mem (cls_subset_cdisk c t p2 p3 hκ hκ1 a b hx),
        Pi.one_apply, mul_one]
      exact abs_farTerm_le κ c t p2 p3 p1 x a b
    · rw [indicator_of_notMem hx, abs_zero]
      exact mul_nonneg (by norm_num) (indicator_nonneg (fun _ _ => zero_le_one) x)
  unfold farBd
  calc _ ≤ ∑ a : Bool, |∑ b : Bool, _| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : Bool, ∑ b : Bool,
        8 * (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator 1 x :=
      Finset.sum_le_sum fun a _ => (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun b _ => hterm a b)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool]; ring

theorem measurable_farBd_uncurry :
    Measurable fun z : Pt × Pt => farBd κ c t p2 p3 z.1 z.2 := by
  classical
  unfold farBd
  simp only [indicator_apply]
  refine Finset.measurable_sum _ fun a _ => Finset.measurable_sum _ fun b _ =>
    Measurable.ite ((measurableSet_cls κ c t p2 p3 a b).preimage measurable_snd) ?_
      measurable_const
  exact (((measurable_Qx κ c t p2 p3).comp measurable_snd).mul
    ((measurable_vab_bits κ c t p2 p3 a b).comp measurable_fst)).sub
    (((measurable_bit_pair κ c t p3).mul ((measurable_dQx κ c t p2 p3).comp measurable_snd)).mul
      measurable_const)

/-- `farBd` is integrable on `D₁ × {|x| > r₃}`. -/
theorem integrable_farBd {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) :
    Integrable (fun z : Pt × Pt => farBd κ c t p2 p3 z.1 z.2)
      ((volume.restrict (D1d p2)).prod (volume.restrict (farSet p3))) := by
  have : IsFiniteMeasure (volume.restrict (D1d p2)) :=
    isFiniteMeasure_restrict.2 (volume_D1d_ne_top p2)
  have hfin : (volume.restrict (farSet p3)) (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)) ≠ ∞ :=
    ne_top_of_le_ne_top (volume_cdisk_ne_top (0, 0) ((1 + κ) / (1 - κ) * nrm p2))
      (Measure.restrict_apply_le (farSet p3) (cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)))
  have h32 : Integrable (fun _ : Pt => (32 : ℝ)) (volume.restrict (D1d p2)) := integrable_const _
  have hind : Integrable ((cdisk (0, 0) ((1 + κ) / (1 - κ) * nrm p2)).indicator (1 : Pt → ℝ))
      (volume.restrict (farSet p3)) := by
    rw [integrable_indicator_iff (measurableSet_cdisk' _ _)]
    exact integrableOn_const hfin
  have hg := Integrable.mul_prod h32 hind
  refine hg.mono' (measurable_farBd_uncurry κ c t p2 p3).aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  exact abs_farBd_le c t p2 p3 hκ hκ1 z.1 z.2

/-! ## The pointwise bound -/

/-- **Pointwise far bound.** For `p₁ ∈ D₁` and `|x| > r₃`, with the Harris bound `hbad` of G7(b):
`P(x bad, E₂, E₃ | F, x) ≤ farBd p₁ x`. -/
theorem pBad23_le_farBd
    (hbad : ∀ p1 x, nrm p1 < nrm p2 → nrm p3 < nrm x → x ∉ regR κ p2 → x ∉ regR κ p3 →
      pBad23 κ c t p1 p2 p3 x ≤
        Qf (k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1) (Ax κ c t p3 x) *
          Jg κ c t p2 p3
            (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1))
    (p1 x : Pt) (hp1 : nrm p1 < nrm p2) (hx : nrm p3 < nrm x) :
    pBad23 κ c t p1 p2 p3 x ≤ farBd κ c t p2 p3 p1 x := by
  by_cases hR : x ∈ regR κ p2 ∪ regR κ p3
  · rw [pBad23_eq_zero_of_mem_regR κ c t p1 p2 p3 x hR]
    have h0 : farBd κ c t p2 p3 p1 x = 0 := by
      unfold farBd
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
        indicator_of_notMem (fun h => ?_) _
      rcases hR with h2 | h3
      · exact h.2.1 h2
      · exact h.2.2.1 h3
    rw [h0]
  · have hR2 : x ∉ regR κ p2 := fun h => hR (Or.inl h)
    have hR3 : x ∉ regR κ p3 := fun h => hR (Or.inr h)
    have hJei : Jg κ c t p2 p3
        (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
        (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1) =
        ∑ a : Bool, ∑ b : Bool, vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
          (bit (gdisk κ c t (nrm p3) p3) p1) a b *
            patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x := by
      rw [Nat.add_right_comm (k2c κ c t p2 p3), Nat.add_right_comm (k3c κ c t p2 p3)]
      exact eq_sum_mob_bit _ _ _ _ _ x
    have hJe : Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x)
        (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x) =
        ∑ a : Bool, ∑ b : Bool, Dlt κ c t p2 p3 a b *
          patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x :=
      eq_sum_mob_bit _ _ _ _ _ x
    have hfar : farBd κ c t p2 p3 p1 x = ∑ a : Bool, ∑ b : Bool,
        patInd (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b x *
          (Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
            vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
              (bit (gdisk κ c t (nrm p3) p3) p1) a b -
          (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
            Dlt κ c t p2 p3 a b) := by
      unfold farBd
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      by_cases hp : x ∈ patSet (gdisk κ c t (nrm p3) p2) (gdisk κ c t (nrm p3) p3) a b
      · rw [indicator_of_mem ((mem_cls_iff κ c t p2 p3 hx hR2 hR3 a b).2 hp), patInd,
          indicator_of_mem hp, Pi.one_apply, one_mul]
      · rw [indicator_of_notMem (fun h => hp ((mem_cls_iff κ c t p2 p3 hx hR2 hR3 a b).1 h)),
          patInd, indicator_of_notMem hp, zero_mul]
    have hmono := Jg_mono κ c t p2 p3
      (Nat.le_add_right (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x)
        (bit (gdisk κ c t (nrm p3) p2) p1))
      (Nat.le_add_right (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x)
        (bit (gdisk κ c t (nrm p3) p3) p1))
    have hχ := bit_le_one (gdisk κ c t (nrm p3) x) p1
    have hχ0 := bit_real_nonneg (gdisk κ c t (nrm p3) x) p1
    have hdQ := dQf_nonneg (k0x κ c t p2 p3 x) (Ax κ c t p3 x)
    have hprod := mul_le_mul_of_nonneg_left hmono (mul_nonneg hχ0 hdQ)
    calc pBad23 κ c t p1 p2 p3 x
        ≤ Qf (k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1) (Ax κ c t p3 x) *
          Jg κ c t p2 p3
            (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x +
              bit (gdisk κ c t (nrm p3) p3) p1) := hbad p1 x hp1 hx hR2 hR3
      _ = (Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) - (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) *
            dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) *
          Jg κ c t p2 p3
            (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x +
              bit (gdisk κ c t (nrm p3) p3) p1) := by rw [Qf_add_bit _ hχ]
      _ ≤ Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
          Jg κ c t p2 p3
            (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x +
              bit (gdisk κ c t (nrm p3) p3) p1) -
          (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
          Jg κ c t p2 p3 (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x) := by nlinarith [hprod]
      _ = farBd κ c t p2 p3 p1 x := by
        rw [hJei, hJe, hfar]
        simp only [Fintype.sum_bool]
        ring

/-! ## The integrated bound -/

theorem integrableOn_vab_bits (a b : Bool) :
    IntegrableOn (fun p1 => vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1)
      (bit (gdisk κ c t (nrm p3) p3) p1) a b) (D1d p2) :=
  integrableOn_of_bdd (volume_D1d_ne_top p2) (measurable_vab_bits κ c t p2 p3 a b)
    fun p => abs_vab_le κ c t p2 p3 _ _ a b

theorem integrableOn_bit (B : Set Pt) (hB : MeasurableSet B) :
    IntegrableOn (fun p => (bit B p : ℝ)) (D1d p2) :=
  integrableOn_of_bdd (volume_D1d_ne_top p2) (measurable_bit_real hB) fun p => by
    rw [abs_of_nonneg (bit_real_nonneg _ _)]; exact bit_real_le_one _ _

theorem setIntegral_bit (x : Pt) :
    ∫ p1 in D1d p2, (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) =
      area (D1d p2 ∩ gdisk κ c t (nrm p3) x) := by
  simp_rw [bit_cast]
  rw [integral_indicator_one (measurableSet_gdisk _ _ _ _ _), measureReal_def,
    Measure.restrict_apply (measurableSet_gdisk _ _ _ _ _), inter_comm]
  rfl

/-- `Q(k₀, A_x)` is integrable on each class (bounded, measurable, bounded class). -/
theorem integrableOn_Qx_cls {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) :
    IntegrableOn (fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)) (cls κ c t p2 p3 a b) :=
  integrableOn_of_bdd (volume_cls_ne_top c t p2 p3 hκ hκ1 a b) (measurable_Qx κ c t p2 p3)
    fun x => abs_Qf_le _ _

/-- `fc dQ_{k₀}(A_x)` is integrable on each class. -/
theorem integrableOn_fc_dQ_cls {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (a b : Bool) :
    IntegrableOn (fun x => fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))
      (cls κ c t p2 p3 a b) := by
  have hc : 0 ≤ (Real.pi * nrm p2 ^ 2)⁻¹ := inv_nonneg.2 (by positivity)
  refine integrableOn_of_bdd (volume_cls_ne_top c t p2 p3 hκ hκ1 a b)
    ((measurable_fcx κ c t p2 p3).mul (measurable_dQx κ c t p2 p3))
    (C := (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2)) fun x => ?_
  have h0 : 0 ≤ fcx κ c t p2 p3 x := mul_nonneg hc (area_nonneg _)
  have hle : fcx κ c t p2 p3 x ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2) :=
    mul_le_mul_of_nonneg_left (area_le_area inter_subset_left (volume_D1d_ne_top p2)) hc
  rw [abs_mul, abs_of_nonneg h0]
  calc _ ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2) * 1 :=
        mul_le_mul hle (abs_dQf_le _ _) (abs_nonneg _) (by linarith)
    _ = _ := mul_one _

/-- The `p₁` integral of `farBd` at a far point `x`. -/
theorem setIntegral_farBd (hr2 : 0 < nrm p2) (x : Pt) :
    ∫ p1 in D1d p2, farBd κ c t p2 p3 p1 x =
      (Real.pi * nrm p2 ^ 2) * ∑ a : Bool, ∑ b : Bool, (cls κ c t p2 p3 a b).indicator (fun x =>
        Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) * Ev κ c t p2 p3 a b -
          Dlt κ c t p2 p3 a b * (fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))) x := by
  have hcst : Real.pi * nrm p2 ^ 2 ≠ 0 := by positivity
  have hterm : ∀ a b, IntegrableOn (fun p1 => (cls κ c t p2 p3 a b).indicator (fun x =>
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        vab κ c t p2 p3 (bit (gdisk κ c t (nrm p3) p2) p1) (bit (gdisk κ c t (nrm p3) p3) p1) a b -
      (bit (gdisk κ c t (nrm p3) x) p1 : ℝ) * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) *
        Dlt κ c t p2 p3 a b) x) (D1d p2) := by
    intro a b
    by_cases hx : x ∈ cls κ c t p2 p3 a b
    · simp only [indicator_of_mem hx]
      exact ((integrableOn_vab_bits κ c t p2 p3 a b).const_mul _).sub
        (((integrableOn_bit p2 _ (measurableSet_gdisk _ _ _ _ _)).mul_const _).mul_const _)
    · simp only [indicator_of_notMem hx]
      exact integrableOn_zero
  unfold farBd
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => hterm a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => hterm a b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hx : x ∈ cls κ c t p2 p3 a b
  · simp only [indicator_of_mem hx]
    rw [integral_sub ((integrableOn_vab_bits κ c t p2 p3 a b).const_mul _)
      (((integrableOn_bit p2 _ (measurableSet_gdisk _ _ _ _ _)).mul_const _).mul_const _),
      integral_const_mul, integral_mul_const, integral_mul_const, setIntegral_bit]
    unfold Ev fcx p1Avg
    field_simp
    simp only [D1d]
  · simp only [indicator_of_notMem hx, integral_zero, mul_zero]

/-- **G8 (Lemma 3.6, region coupling).** For `0 < κ < 1`, `r₂ > 0` and the Harris bound `hbad`
(G7(b) with G5): `E_{p₁}[E[N_far 1{E₂E₃} | F]] ≤ ∑_{ab} (Ē v_ab IQ_ab - v_ab(00) K_ab)`. -/
theorem p1Avg_farTerm_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ < 1) (hr2 : 0 < nrm p2)
    (hbad : ∀ p1 x, nrm p1 < nrm p2 → nrm p3 < nrm x → x ∉ regR κ p2 → x ∉ regR κ p3 →
      pBad23 κ c t p1 p2 p3 x ≤
        Qf (k0x κ c t p2 p3 x + bit (gdisk κ c t (nrm p3) x) p1) (Ax κ c t p3 x) *
          Jg κ c t p2 p3
            (k2c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p2) x + bit (gdisk κ c t (nrm p3) p2) p1)
            (k3c κ c t p2 p3 + bit (gdisk κ c t (nrm p3) p3) x + bit (gdisk κ c t (nrm p3) p3) p1)) :
    p1Avg (nrm p2) (fun p1 => farTerm κ c t p1 p2 p3) ≤
      ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) := by
  have hcst : 0 < Real.pi * nrm p2 ^ 2 := by positivity
  have hInt := integrable_farBd c t p2 p3 hκ hκ1
  -- monotonicity in `x`, then in `p₁` (no measurability of `pBad23` is needed)
  have h1 : ∫ p1 in D1d p2, farTerm κ c t p1 p2 p3 ≤
      ∫ p1 in D1d p2, ∫ x in farSet p3, farBd κ c t p2 p3 p1 x := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun p1 =>
      integral_nonneg fun x => pBad23_nonneg_of_atom κ c t p2 p3 p1 x) hInt.integral_prod_left ?_
    filter_upwards [hInt.prod_right_ae, ae_restrict_mem (measurableSet_D1d p2)] with p1 hp1i hp1
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => pBad23_nonneg_of_atom κ c t p2 p3 p1 x)
      hp1i ?_
    filter_upwards [ae_restrict_mem (measurableSet_farSet p3)] with x hx
    exact pBad23_le_farBd κ c t p2 p3 hbad p1 x hp1 hx
  -- Fubini
  have h2 : ∫ p1 in D1d p2, ∫ x in farSet p3, farBd κ c t p2 p3 p1 x =
      ∫ x in farSet p3, ∫ p1 in D1d p2, farBd κ c t p2 p3 p1 x :=
    integral_integral_swap hInt
  -- the class integrals
  have hQ : ∀ a b, IntegrableOn (fun x => Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))
      (cls κ c t p2 p3 a b) := fun a b =>
    integrableOn_of_bdd (volume_cls_ne_top c t p2 p3 hκ hκ1 a b) (measurable_Qx κ c t p2 p3)
      fun x => abs_Qf_le _ _
  have hF : ∀ a b, IntegrableOn
      (fun x => fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))
      (cls κ c t p2 p3 a b) := by
    intro a b
    refine integrableOn_of_bdd (volume_cls_ne_top c t p2 p3 hκ hκ1 a b)
      ((measurable_fcx κ c t p2 p3).mul (measurable_dQx κ c t p2 p3))
      (C := (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2)) fun x => ?_
    have h0 : 0 ≤ fcx κ c t p2 p3 x :=
      mul_nonneg (inv_nonneg.2 hcst.le) (area_nonneg _)
    have hle : fcx κ c t p2 p3 x ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2) :=
      mul_le_mul_of_nonneg_left (area_le_area inter_subset_left (volume_D1d_ne_top p2))
        (inv_nonneg.2 hcst.le)
    rw [abs_mul, abs_of_nonneg h0]
    calc _ ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * area (D1d p2) * 1 :=
          mul_le_mul hle (abs_dQf_le _ _) (abs_nonneg _) (by linarith)
      _ = _ := mul_one _
  have hG : ∀ a b, IntegrableOn (fun x =>
      Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) * Ev κ c t p2 p3 a b -
        Dlt κ c t p2 p3 a b * (fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x)))
      (cls κ c t p2 p3 a b) := fun a b =>
    ((hQ a b).mul_const _).sub ((hF a b).const_mul _)
  have h4 : ∫ x in farSet p3, (Real.pi * nrm p2 ^ 2) * ∑ a : Bool, ∑ b : Bool,
      (cls κ c t p2 p3 a b).indicator (fun x =>
        Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) * Ev κ c t p2 p3 a b -
          Dlt κ c t p2 p3 a b * (fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))) x =
      (Real.pi * nrm p2 ^ 2) * ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b) := by
    have hind : ∀ a b, Integrable ((cls κ c t p2 p3 a b).indicator (fun x =>
        Qf (k0x κ c t p2 p3 x) (Ax κ c t p3 x) * Ev κ c t p2 p3 a b -
          Dlt κ c t p2 p3 a b * (fcx κ c t p2 p3 x * dQf (k0x κ c t p2 p3 x) (Ax κ c t p3 x))))
        (volume.restrict (farSet p3)) := fun a b =>
      (integrable_indicator_iff (measurableSet_cls κ c t p2 p3 a b)).2
        ((hG a b).mono_measure Measure.restrict_le_self)
    rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      hind a b]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => hind a b]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [setIntegral_indicator (measurableSet_cls κ c t p2 p3 a b),
      inter_eq_right.2 (cls_subset_farSet κ c t p2 p3 a b)]
    rw [integral_sub ((hQ a b).mul_const _) ((hF a b).const_mul _), integral_mul_const,
      integral_const_mul]
    unfold IQ Kc
    ring
  unfold p1Avg
  calc (Real.pi * nrm p2 ^ 2)⁻¹ * ∫ p1 in {q : Pt | nrm q < nrm p2}, farTerm κ c t p1 p2 p3
      ≤ (Real.pi * nrm p2 ^ 2)⁻¹ * ∫ p1 in D1d p2, ∫ x in farSet p3, farBd κ c t p2 p3 p1 x :=
        mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hcst.le)
    _ = (Real.pi * nrm p2 ^ 2)⁻¹ * ((Real.pi * nrm p2 ^ 2) * ∑ a : Bool, ∑ b : Bool,
        (Ev κ c t p2 p3 a b * IQ κ c t p2 p3 a b - Dlt κ c t p2 p3 a b * Kc κ c t p2 p3 a b)) := by
        rw [h2, (integral_congr_ae (Filter.Eventually.of_forall fun x =>
          setIntegral_farBd κ c t p2 p3 hr2 x)).trans h4]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ hcst.ne', one_mul]

end

end Gap2

end

end TSPConstantL2
