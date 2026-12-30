/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstantL2.Gap2Prob.FarLimit

/-!
# G4: the upper limit of the far part

`g4Stmt_holds`: for `0 < κ < 1`, `t > 0` and a measurable cell `C`, `G4Stmt κ c t C` holds. The proof
is `limsup_tuples_le_of_dominated` (P1 `Prob/Marked.lean`) with `k = 4` and `F = QF`:

* `B m v = sup_{i} 1{v ∈ cube(4 + (i + m) + 1)} E[QF | v]` (`Bfar`); it decreases in `m` to the upper
  limit of the conditional expectations, which is at most `farF v` (`limsup_condInt_le`), and
  `∫ farF = ∫_C farPart` (`lintegral_farF`).
* The majorant (`condInt_QF_le`): on the cube, `D(o, p_j) = |v_j|` (`Dn_marked_zero_cube`); `QF ≠ 0`
  forces `|v0| < |v1| < |v2|`, `d₃(o) = |v2|` and `|v3| < Rfar(|v2|)` (`far_cond`: `x` bad and
  `d₃(x) <= |x| + |v2|`), so the conditional expectation is at most
  `1{|v0|, |v1| <= |v2|, |v3| <= Rfar(|v2|)} tailG(|v2| / 2)` (`torPi_third_gt_le_tailG`).
* This is at most the product of Gaussians `farH` (`farDom_le_farH`), which is integrable
  (`Integrable.fintype_prod`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstantL2

open TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace Gap2

variable {κ c t : ℝ}

/-! ## Distances from the origin on the cube -/

/-- On the cube, the rescaled torus distance from the origin to a marked point is its plane norm. -/
theorem Dn_marked_zero_cube {k m : ℕ} (v : Fin k → Pt) (z : Fin m → Tor) (l : Fin k)
    (hv : v l ∈ cubeQ (k + m + 1)) :
    Dn (marked (k + m + 1) v z) (stdTuple k m 0) (stdTuple k m l.succ) = nrm (v l) := by
  have hn : k + m + 1 ≠ 0 := by omega
  rw [Dn_apply, WP_P6.marked_stdTuple, WP_P6.marked_stdTuple, Fin.cons_zero, Fin.cons_succ,
    sqrt_mul_torDist_zero hn, torLift_iota hn hv]
  rfl

/-! ## The pathwise conditions of a selected far configuration -/

/-- **A selected configuration with a bad far point**: `r₀ < r₁ < r₂`, `d₃(o) = r₂` and
`r₃ < Rfar(r₂)` for the distances `r_l` from `o` to the points of the tuple. -/
theorem far_cond (hκ : 0 < κ) (hκ1 : κ < 1) {n : ℕ} (hn : 4 < n) {x : Fin n → Tor} {τ : Tuple 4 n}
    {C : Set (ℝ × ℝ × ℝ)} {r : Fin 4 → ℝ} (he : ∀ l : Fin 4, Dn x (τ 0) (τ l.succ) = r l)
    (hsel : sSel κ c t C (Dn x) (Fin.castSuccEmb.trans τ))
    (hbad : gap (Dn x) (pot κ c (Dn x)) (τ 0) (τ 4) < t) :
    r 0 < r 1 ∧ r 1 < r 2 ∧ r 3 < Rfar κ c t (r 2) ∧ kth (Dn x) 3 (τ 0) = r 2 := by
  set d := Dn x with hd
  set σ : Tuple 3 n := Fin.castSuccEmb.trans τ with hσ
  have htrip := hsel.1
  have e1 : d (σ 0) (σ 1) = r 0 := he 0
  have e2 : d (σ 0) (σ 2) = r 1 := he 1
  have e3 : d (σ 0) (σ 3) = r 2 := he 2
  have e4 : d (τ 0) (τ 4) = r 3 := he 3
  have hn3 : 3 < n := by omega
  have h01 : r 0 < r 1 := by
    rw [← e1, ← e2]
    exact htrip.1
  have h12 : r 1 < r 2 := by
    rw [← e2, ← e3]
    exact htrip.2.1
  have hr0 : 0 ≤ r 0 := by
    rw [← e1]
    exact Dn_nonneg x _ _
  have hk : kth d 3 (σ 0) = r 2 := by
    rw [← e3]
    exact le_antisymm (kth_le_of_sTrip htrip hn3) (le_kth_of_sTrip htrip hn3)
  -- the third nearest distance of `x` is at most `r₃ + r₂`
  have hx : kth d 3 (τ 4) ≤ r 3 + r 2 := by
    have h0 : d (τ 4) (τ 0) ≤ r 3 + r 2 := by
      rw [hd, Dn_symm, ← hd, e4]
      linarith
    have h1 : d (τ 4) (τ 1) ≤ r 3 + r 2 := by
      have := Dn_triangle x (τ 4) (τ 0) (τ 1)
      rw [Dn_symm x (τ 4) (τ 0)] at this
      have e : Dn x (τ 0) (τ 1) = r 0 := he 0
      have e' : Dn x (τ 0) (τ 4) = r 3 := he 3
      rw [hd]
      linarith
    have h2 : d (τ 4) (τ 2) ≤ r 3 + r 2 := by
      have := Dn_triangle x (τ 4) (τ 0) (τ 2)
      rw [Dn_symm x (τ 4) (τ 0)] at this
      have e : Dn x (τ 0) (τ 2) = r 1 := he 1
      have e' : Dn x (τ 0) (τ 4) = r 3 := he 3
      rw [hd]
      linarith
    exact kth_le_of_three hn3 (τ.injective.ne (by decide : (0 : Fin 5) ≠ 4))
      (τ.injective.ne (by decide : (1 : Fin 5) ≠ 4)) (τ.injective.ne (by decide : (2 : Fin 5) ≠ 4))
      (τ.injective.ne (by decide : (0 : Fin 5) ≠ 1)) (τ.injective.ne (by decide : (0 : Fin 5) ≠ 2))
      (τ.injective.ne (by decide : (1 : Fin 5) ≠ 2)) h0 h1 h2
  -- `x` bad
  have hb : d (τ 0) (τ 4) - pot κ c d (τ 0) - pot κ c d (τ 4) < t :=
    (le_max_left _ _).trans_lt hbad
  have hk' : third d (τ 0) = r 2 := hk
  have hx' : third d (τ 4) ≤ r 3 + r 2 := hx
  unfold pot at hb
  rw [e4, hk'] at hb
  have hκ0 : 0 < 1 - κ := by linarith
  have hmul : κ * third d (τ 4) ≤ κ * (r 3 + r 2) := mul_le_mul_of_nonneg_left hx' hκ.le
  have habs : c + t ≤ |c + t| := le_abs_self _
  have hfar : r 3 < Rfar κ c t (r 2) := by
    unfold Rfar
    rw [lt_div_iff₀ hκ0]
    linarith
  exact ⟨h01, h12, hfar, hk⟩

/-! ## The majorant of the conditional expectation -/

open Classical in
/-- The bound of the conditional expectation of `QF` on the cube. -/
def farDom (κ c t : ℝ) (v : Fin 4 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (if nrm (v 0) ≤ nrm (v 2) ∧ nrm (v 1) ≤ nrm (v 2) ∧
    nrm (v 3) ≤ Rfar κ c t (nrm (v 2)) then tailG (nrm (v 2) / 2) else 0)

theorem QF_le_one (C : Set (ℝ × ℝ × ℝ)) (n : ℕ) (x : Fin n → Tor) (τ : Tuple 4 n) :
    QF κ c t C n x τ ≤ 1 := by
  unfold QF Q4val
  split_ifs <;> simp

/-- **The majorant on the cube**: for `m ≥ 5` free points and `v` in the cube, the conditional
expectation of `QF` is at most `farDom v`. -/
theorem condInt_QF_le (hκ : 0 < κ) (hκ1 : κ < 1) (C : Set (ℝ × ℝ × ℝ)) {m : ℕ} (hm : 5 ≤ m)
    (v : Fin 4 → Pt) (hv : ∀ j, v j ∈ cubeQ (4 + m + 1)) :
    ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m ≤
      farDom κ c t v := by
  classical
  set S : Set (Fin m → Tor) := {z | nrm (v 2) / 2 <
    third (Dn (marked (4 + m + 1) v z)) (stdTuple 4 m 0)} with hS
  have key : ∀ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ≠ 0 →
      (nrm (v 0) ≤ nrm (v 2) ∧ nrm (v 1) ≤ nrm (v 2) ∧ nrm (v 3) ≤ Rfar κ c t (nrm (v 2))) ∧
        z ∈ S := by
    intro z hz
    have hs : sSel κ c t C (Dn (marked (4 + m + 1) v z)) (Fin.castSuccEmb.trans (stdTuple 4 m)) ∧
        gap (Dn (marked (4 + m + 1) v z)) (pot κ c (Dn (marked (4 + m + 1) v z)))
          ((Fin.castSuccEmb.trans (stdTuple 4 m)) 0) (stdTuple 4 m (Fin.last 4)) < t := by
      by_contra hn
      unfold QF Q4val at hz
      rw [if_neg hn, ENNReal.ofReal_zero] at hz
      exact hz rfl
    obtain ⟨h01, h12, h3, hk⟩ := far_cond (r := fun l => nrm (v l)) hκ hκ1 (by omega)
      (fun l => Dn_marked_zero_cube v z l (hv l)) hs.1 hs.2
    have hr1 : 0 ≤ nrm (v 1) := nrm_nonneg _
    refine ⟨⟨(h01.trans h12).le, h12.le, h3.le⟩, ?_⟩
    show nrm (v 2) / 2 < third (Dn (marked (4 + m + 1) v z)) (stdTuple 4 m 0)
    rw [← kth_three, hk]
    linarith
  by_cases hc : nrm (v 0) ≤ nrm (v 2) ∧ nrm (v 1) ≤ nrm (v 2) ∧ nrm (v 3) ≤ Rfar κ c t (nrm (v 2))
  · have hpt : ∀ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ≤
        S.indicator 1 z := by
      intro z
      by_cases hz : QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) = 0
      · rw [hz]
        exact zero_le
      · rw [indicator_of_mem (key z hz).2]
        exact QF_le_one C _ _ _
    unfold farDom
    rw [if_pos hc]
    calc ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m
        ≤ ∫⁻ z, S.indicator 1 z ∂torPi m := lintegral_mono hpt
      _ ≤ torPi m S := lintegral_indicator_one_le S
      _ ≤ ENNReal.ofReal (tailG (nrm (v 2) / 2)) :=
        torPi_third_gt_le_tailG (by omega) (by omega) v 0 _
  · have h0 : ∀ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) = 0 := by
      intro z
      by_contra hz
      exact hc (key z hz).1
    rw [lintegral_congr h0, lintegral_zero]
    exact zero_le

/-! ## The integrable product of Gaussians -/

/-- `A₁ = 8 κ² / (1 - κ)²`: `Rfar(r)² ≤ A₁ r² + A₀`. -/
def fA1 (κ : ℝ) : ℝ := 8 * κ ^ 2 / (1 - κ) ^ 2

/-- `A₀ = 2 (c + t)² / (1 - κ)²`. -/
def fA0 (κ c t : ℝ) : ℝ := 2 * (c + t) ^ 2 / (1 - κ) ^ 2

/-- The rate of the Gaussian in the far point. -/
def fa' (κ : ℝ) : ℝ := Real.pi / (512 * (1 + fA1 κ))

/-- The rates of the four Gaussians. -/
def fRate (κ : ℝ) : Fin 4 → ℝ := ![Real.pi / 512, Real.pi / 512, Real.pi / 512, fa' κ]

/-- **The dominating function**: `16 e^{a' A₀} ∏_j e^{-b_j |v_j|²}`. -/
def farH (κ c t : ℝ) (v : Fin 4 → Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (16 * Real.exp (fa' κ * fA0 κ c t) *
    ∏ j, Real.exp (-(fRate κ j * euclidNorm (v j) ^ 2)))

theorem fA1_nonneg (κ : ℝ) : 0 ≤ fA1 κ := by
  unfold fA1
  positivity

theorem fa'_pos (κ : ℝ) : 0 < fa' κ := by
  unfold fa'
  have := fA1_nonneg κ
  positivity

theorem fRate_pos (κ : ℝ) (j : Fin 4) : 0 < fRate κ j := by
  fin_cases j
  · show 0 < Real.pi / 512
    positivity
  · show 0 < Real.pi / 512
    positivity
  · show 0 < Real.pi / 512
    positivity
  · exact fa'_pos κ

theorem Rfar_sq_le (hκ1 : κ < 1) (r : ℝ) :
    Rfar κ c t r ^ 2 ≤ fA1 κ * r ^ 2 + fA0 κ c t := by
  have hκ0 : 0 < (1 - κ) ^ 2 := by
    have : 0 < 1 - κ := by linarith
    positivity
  have he : fA1 κ * r ^ 2 + fA0 κ c t = (8 * κ ^ 2 * r ^ 2 + 2 * (c + t) ^ 2) / (1 - κ) ^ 2 := by
    unfold fA1 fA0
    field_simp
  rw [he]
  unfold Rfar
  rw [div_pow]
  refine div_le_div_of_nonneg_right ?_ hκ0.le
  have h := sq_abs (c + t)
  nlinarith [sq_nonneg (2 * κ * r - |c + t|)]

theorem nrm_eq_euclidNorm (p : Pt) : nrm p = euclidNorm p := nrm_eq_sqrt p

/-- `farDom ≤ farH`. -/
theorem farDom_le_farH (hκ1 : κ < 1) (v : Fin 4 → Pt) :
    farDom κ c t v ≤ farH κ c t v := by
  classical
  unfold farDom farH
  refine ENNReal.ofReal_le_ofReal ?_
  split_ifs with hc
  · obtain ⟨h0, h1, h3⟩ := hc
    set r := nrm (v 2) with hr
    have hr0 : 0 ≤ r := nrm_nonneg _
    have e : ∀ j, euclidNorm (v j) = nrm (v j) := fun j => (nrm_eq_euclidNorm (v j)).symm
    rw [Fin.prod_univ_four, e 0, e 1, e 2, e 3, ← hr]
    simp only [fRate, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    unfold tailG
    rw [max_eq_left (by linarith)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hn0 := nrm_nonneg (v 0)
    have hn1 := nrm_nonneg (v 1)
    have hn3 := nrm_nonneg (v 3)
    have q0 : nrm (v 0) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hn0 h0 2
    have q1 : nrm (v 1) ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hn1 h1 2
    have q3 : nrm (v 3) ^ 2 ≤ fA1 κ * r ^ 2 + fA0 κ c t :=
      (pow_le_pow_left₀ hn3 h3 2).trans (Rfar_sq_le hκ1 r)
    have ha : 0 ≤ Real.pi / 512 := by positivity
    have ha' := fa'_pos κ
    have hA := fA1_nonneg κ
    have hA' : fa' κ * fA1 κ ≤ Real.pi / 512 := by
      unfold fa'
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have := Real.pi_pos
      nlinarith
    have p0 := mul_le_mul_of_nonneg_left q0 ha
    have p1 := mul_le_mul_of_nonneg_left q1 ha
    have p3 := mul_le_mul_of_nonneg_left q3 ha'.le
    have p4 := mul_le_mul_of_nonneg_right hA' (sq_nonneg r)
    nlinarith [Real.pi_pos]
  · have : 0 ≤ ∏ j, Real.exp (-(fRate κ j * euclidNorm (v j) ^ 2)) :=
      Finset.prod_nonneg fun j _ => (Real.exp_pos _).le
    have : 0 ≤ Real.exp (fa' κ * fA0 κ c t) := (Real.exp_pos _).le
    positivity

theorem continuous_euclidNorm' : Continuous fun p : Pt => euclidNorm p :=
  Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))

theorem integrable_gauss {b : ℝ} (hb : 0 < b) :
    Integrable fun p : Pt => Real.exp (-(b * euclidNorm p ^ 2)) := by
  have hm : Measurable fun p : Pt => ENNReal.ofReal (Real.exp (-(b * euclidNorm p ^ 2))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.comp
      ((continuous_const.mul (continuous_euclidNorm'.pow 2)).neg)).measurable
  have h := integrable_toReal_of_lintegral_ne_top hm.aemeasurable
    (WP_P6.lintegral_exp_neg_mul_euclidNorm_sq_ne_top hb)
  refine h.congr (ae_of_all _ fun p => ?_)
  exact ENNReal.toReal_ofReal (Real.exp_pos _).le

/-- **The dominating function is integrable.** -/
theorem lintegral_farH_ne_top (κ c t : ℝ) : ∫⁻ v, farH κ c t v ≠ ∞ := by
  have hint : Integrable (fun v : Fin 4 → Pt => ∏ j, Real.exp (-(fRate κ j * euclidNorm (v j) ^ 2)))
      (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun j (p : Pt) => Real.exp (-(fRate κ j * euclidNorm p ^ 2)))
      fun j => integrable_gauss (fRate_pos κ j)
  have h2 := (hint.const_mul (16 * Real.exp (fa' κ * fA0 κ c t))).lintegral_lt_top
  exact h2.ne

/-! ## The majorants `B_m` and the assembly -/

/-- `B_m v = sup_i 1{v ∈ cube} E[QF | v]` at `i + m` free points. -/
def Bfar (κ c t : ℝ) (C : Set (ℝ × ℝ × ℝ)) (m : ℕ) (v : Fin 4 → Pt) : ℝ≥0∞ :=
  ⨆ i : ℕ, (WP_P3.cubePi 4 (4 + (i + m) + 1)).indicator (WP_P3.condInt 4 (QF κ c t C) (i + m)) v

theorem measurable_Bfar {C : Set (ℝ × ℝ × ℝ)} (hC : MeasurableSet C) (m : ℕ) :
    Measurable (Bfar κ c t C m) :=
  Measurable.iSup fun i => (WP_P3.measurable_condInt 4 _ (QF_meas κ c t hC) (i + m)).indicator
    (WP_P3.measurableSet_cubePi 4 _)

theorem le_Bfar (C : Set (ℝ × ℝ × ℝ)) (m : ℕ) (v : Fin 4 → Pt)
    (hv : ∀ j, v j ∈ cubeQ (4 + m + 1)) :
    ∫⁻ z, QF κ c t C (4 + m + 1) (marked (4 + m + 1) v z) (stdTuple 4 m) ∂torPi m ≤
      Bfar κ c t C m v := by
  refine le_iSup_of_le 0 ?_
  simp only [zero_add]
  rw [indicator_of_mem (show v ∈ WP_P3.cubePi 4 (4 + m + 1) from fun j _ => hv j)]
  rfl

theorem Bfar_le_farH (hκ : 0 < κ) (hκ1 : κ < 1) (C : Set (ℝ × ℝ × ℝ)) {m : ℕ} (hm : 5 ≤ m)
    (v : Fin 4 → Pt) : Bfar κ c t C m v ≤ farH κ c t v := by
  refine iSup_le fun i => ?_
  by_cases hv : v ∈ WP_P3.cubePi 4 (4 + (i + m) + 1)
  · rw [indicator_of_mem hv]
    exact (condInt_QF_le hκ hκ1 C (by omega) v fun j => hv j (mem_univ j)).trans
      (farDom_le_farH hκ1 v)
  · rw [indicator_of_notMem hv]
    exact zero_le

theorem Bfar_antitone (C : Set (ℝ × ℝ × ℝ)) (v : Fin 4 → Pt) :
    Antitone fun m => Bfar κ c t C m v := by
  refine antitone_nat_of_succ_le fun m => iSup_le fun i => le_iSup_of_le (i + 1) (le_of_eq ?_)
  rw [show i + 1 + m = i + (m + 1) by omega]

/-- The limit of the majorants at `v` is at most `farF v`. -/
theorem iInf_Bfar_le (hκ : 0 < κ) (ht : 0 < t) (C : Set (ℝ × ℝ × ℝ)) (v : Fin 4 → Pt) :
    ⨅ m, Bfar κ c t C m v ≤ farF κ c t C v := by
  have h : ⨅ m, Bfar κ c t C m v = limsup (fun m : ℕ =>
      (WP_P3.cubePi 4 (4 + m + 1)).indicator (WP_P3.condInt 4 (QF κ c t C) m) v) atTop := by
    rw [limsup_eq_iInf_iSup_of_nat']
    rfl
  rw [h]
  refine (limsup_le_limsup (Eventually.of_forall fun m => ?_)).trans
    (limsup_condInt_le (c := c) hκ ht C v)
  exact indicator_le_self _ _ v

/-- **G4**: the upper limit of the far part, for `0 < κ < 1`, `t > 0` and a measurable cell. -/
theorem g4Stmt_holds (hκ : 0 < κ) (hκ1 : κ < 1) (ht : 0 < t) {C : Set (ℝ × ℝ × ℝ)}
    (hC : MeasurableSet C) : G4Stmt κ c t C := by
  unfold G4Stmt
  simp only [Qn2_eq]
  calc limsup (fun n => (∫⁻ x, ∑ τ : Tuple 4 n, QF κ c t C n x τ ∂torPi n) / n) atTop
      ≤ ∫⁻ v, ⨅ m, Bfar κ c t C m v :=
        limsup_tuples_le_of_dominated 4 (QF κ c t C) (QF_perm κ c t C) (QF_trans κ c t C)
          (QF_meas κ c t hC) (fun v => ⨅ m, Bfar κ c t C m v) (farH κ c t)
          (lintegral_farH_ne_top κ c t) (Bfar κ c t C) (measurable_Bfar hC)
          (Eventually.of_forall fun m v hv => le_Bfar C m v hv)
          ((eventually_ge_atTop 5).mono fun m hm v => Bfar_le_farH hκ hκ1 C hm v)
          (fun v => tendsto_atTop_iInf (Bfar_antitone C v))
    _ ≤ ∫⁻ v, farF κ c t C v := lintegral_mono fun v => iInf_Bfar_le hκ ht C v
    _ = ENNReal.ofReal (∫ q in C, farPart κ c t q) := lintegral_farF hκ hκ1 hC

/-- **The conclusion of `le_liminf_gapSum2`** (`Terms.lean`) from G3 (`g3Stmt_holds`) and G4
(`g4Stmt_holds`) through `le_liminf_gapSum2_of`. -/
theorem le_liminf_gapSum2_proved (hκ : 0 < κ) (hκ1 : κ < 1) (cA : GapData2 κ c) :
    ENNReal.ofReal cA.value ≤
      liminf (fun n => perPoint n fun x => (1 / 2) * gapSum κ c (Dn x)) atTop :=
  le_liminf_gapSum2_of hκ hκ1 cA (fun _ _ hC => g3Stmt_holds hκ hC)
    (fun j _ hC => g4Stmt_holds hκ hκ1 (cA.t_pos j) hC)

end Gap2

end

end TSPConstantL2
