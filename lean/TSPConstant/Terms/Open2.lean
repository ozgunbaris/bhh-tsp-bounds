/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open2.Pieces

/-!
# The open triples of the second kind: `T₃`

Owned by WP-T45 (BLUEPRINT.md Section 4.1): the `T₃` part of `le_liminf_famSum` (Proposition 8.15
`prop:scale3` with the cells of Proposition 8.18 `prop:cells3`). The skeleton has no frozen
declaration here.

Proof (`arch_probability.md` Section 5.6, `paper_prob.md` Section 2.6): the functional of the
events `Q_k` (`Terms/Open1/Basic`), the inclusion of the bins (`Open2/Bridge`), the pieces and
their limits (`Open2/Pieces`); here the size integrals `I₉`, `I₁₁` (`lintegral_h3val`), the level
bound (`open3_level_bound`), the change of variables of Lemma 6.3 and the step functions of the
cells (`cellFun3`, Proposition 8.18).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

theorem ups_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ ups L R := by
  unfold ups
  positivity

theorem ups3_nonneg {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) : 0 ≤ ups3 L R := by
  unfold ups3
  positivity

/-- The sign conditions of the data of Proposition 8.15 used by the size integral. -/
structure T3Pos (D : T3Data) : Prop where
  high : ∀ B ∈ D.high, 0 < B.U0 ∧ 0 ≤ B.L0 ∧ 0 ≤ B.R0 ∧
    ∀ s ∈ B.strips, 0 < s.Ubar ∧ 0 ≤ s.Dlow ∧ 0 ≤ s.L ∧ 0 ≤ s.R
  low : ∀ B ∈ D.low, 0 < B.Ubar ∧ 0 ≤ B.L ∧ 0 ≤ B.R

/-- **The size integral of Proposition 8.15** (paper:1762-1765): the integral over `r > r̄` of
`2κ r⁴` times the Poisson value `h3val D r` is `κ` times the value of the data. -/
theorem lintegral_h3val {κ : ℝ} (hκ : 0 < κ) {D : T3Data} (hP : T3Pos D) (hr0 : 0 ≤ D.rbar) :
    ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * (r ^ 4 * h3val D r)) =
      ENNReal.ofReal (κ * D.value) := by
  set qA : T3High → ℝ → ℝ := fun B r => 2 * (κ * ups B.L0 B.R0) *
    (r ^ 8 * Real.exp (-(r ^ 2 * B.U0))) with hqA
  set sA : T3Strip → ℝ → ℝ := fun s r => 2 * (κ * ups s.L s.R) *
    (r ^ 8 * (Real.exp (-(r ^ 2 * s.Ubar)) * (1 - Real.exp (-(r ^ 2 * s.Dlow))))) with hsA
  set lA : T3Low → ℝ → ℝ := fun B r => 2 * (κ * ups3 B.L B.R) *
    (r ^ 10 * Real.exp (-(r ^ 2 * B.Ubar))) with hlA
  have hq0 : ∀ B ∈ D.high, ∀ r, 0 ≤ qA B r := fun B hB r => by
    obtain ⟨-, h2, h3, -⟩ := hP.high B hB
    have := ups_nonneg h2 h3
    have := Real.exp_pos (-(r ^ 2 * B.U0))
    simp only [hqA]
    positivity
  have hs0 : ∀ B ∈ D.high, ∀ s ∈ B.strips, ∀ r, 0 ≤ sA s r := fun B hB s hs r => by
    obtain ⟨-, h2, h3, h4⟩ := (hP.high B hB).2.2.2 s hs
    have := ups_nonneg h3 h4
    have := Real.exp_pos (-(r ^ 2 * s.Ubar))
    have := WP_P5b.one_sub_exp_neg_nonneg (mul_nonneg (sq_nonneg r) h2)
    simp only [hsA]
    positivity
  have hl0 : ∀ B ∈ D.low, ∀ r, 0 ≤ lA B r := fun B hB r => by
    obtain ⟨-, h2, h3⟩ := hP.low B hB
    have := ups3_nonneg h2 h3
    have := Real.exp_pos (-(r ^ 2 * B.Ubar))
    simp only [hlA]
    positivity
  have hB0 : ∀ B ∈ D.high, ∀ r, 0 ≤ qA B r + (B.strips.map fun s => sA s r).sum :=
    fun B hB r => add_nonneg (hq0 B hB r) (List.sum_nonneg fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact hs0 B hB s hs r)
  have hpt : ∀ r : ℝ, ENNReal.ofReal (2 * κ * (r ^ 4 * h3val D r)) =
      (D.high.map fun B => ENNReal.ofReal (qA B r) +
        (B.strips.map fun s => ENNReal.ofReal (sA s r)).sum).sum +
      (D.low.map fun B => ENNReal.ofReal (lA B r)).sum := by
    intro r
    have eB : ∀ B : T3High, 2 * κ * (r ^ 4 * (g3Quad r B + (B.strips.map (g3Strip r)).sum)) =
        qA B r + (B.strips.map fun s => sA s r).sum := by
      intro B
      rw [mul_add, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      · simp only [hqA, g3Quad, ups]
        ring
      · congr 1
        exact List.map_congr_left fun s _ => by simp only [hsA, g3Strip, ups]; ring
    have e : 2 * κ * (r ^ 4 * h3val D r) =
        (D.high.map fun B => qA B r + (B.strips.map fun s => sA s r).sum).sum +
          (D.low.map fun B => lA B r).sum := by
      unfold h3val
      rw [mul_add, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left,
        ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      · congr 1
        exact List.map_congr_left fun B _ => eB B
      · congr 1
        exact List.map_congr_left fun B _ => by simp only [hlA, g3Low, ups3]; ring
    rw [e, ENNReal.ofReal_add (List.sum_nonneg fun x hx => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
        exact hB0 B hB r) (List.sum_nonneg fun x hx => by
        obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
        exact hl0 B hB r),
      WP_T3.ofReal_list_sum_of_nonneg _ _ fun B hB => hB0 B hB r,
      WP_T3.ofReal_list_sum_of_nonneg _ _ fun B hB => hl0 B hB r]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
    rw [ENNReal.ofReal_add (hq0 B hB r) (List.sum_nonneg fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact hs0 B hB s hs r),
      WP_T3.ofReal_list_sum_of_nonneg _ _ fun s hs => hs0 B hB s hs r]
  have mq : ∀ B, Measurable fun r => ENNReal.ofReal (qA B r) := fun B =>
    ENNReal.measurable_ofReal.comp (by simp only [hqA]; fun_prop)
  have ms : ∀ s, Measurable fun r => ENNReal.ofReal (sA s r) := fun s =>
    ENNReal.measurable_ofReal.comp (by simp only [hsA]; fun_prop)
  have ml : ∀ B, Measurable fun r => ENNReal.ofReal (lA B r) := fun B =>
    ENNReal.measurable_ofReal.comp (by simp only [hlA]; fun_prop)
  have mB : ∀ B : T3High, Measurable fun r => ENNReal.ofReal (qA B r) +
      (B.strips.map fun s => ENNReal.ofReal (sA s r)).sum := fun B =>
    (mq B).add (WP_T3.measurable_list_sum_fun _ _ fun s _ => ms s)
  simp_rw [hpt]
  rw [lintegral_add_left (WP_T3.measurable_list_sum_fun _ _ fun B _ => mB B),
    WP_T3.lintegral_list_sum_fun _ _ _ fun B _ => mB B,
    WP_T3.lintegral_list_sum_fun _ _ _ fun B _ => ml B]
  -- the value of the data, split into the same pieces
  have vq : ∀ B ∈ D.high, 0 ≤ κ * (ups B.L0 B.R0 * Ip 9 B.U0 D.rbar) := fun B hB => by
    obtain ⟨-, h2, h3, -⟩ := hP.high B hB
    exact mul_nonneg hκ.le (mul_nonneg (ups_nonneg h2 h3) (Ip_nonneg 9 _ hr0))
  have vs : ∀ B ∈ D.high, ∀ s ∈ B.strips,
      0 ≤ κ * (ups s.L s.R * (Ip 9 s.Ubar D.rbar - Ip 9 (s.Ubar + s.Dlow) D.rbar)) :=
    fun B hB s hs => by
      obtain ⟨h1, h2, h3, h4⟩ := (hP.high B hB).2.2.2 s hs
      exact mul_nonneg hκ.le (mul_nonneg (ups_nonneg h3 h4) (Ip_sub_nonneg 9 h1 h2 hr0))
  have vl : ∀ B ∈ D.low, 0 ≤ κ * (ups3 B.L B.R * Ip 11 B.Ubar D.rbar) := fun B hB => by
    obtain ⟨-, h2, h3⟩ := hP.low B hB
    exact mul_nonneg hκ.le (mul_nonneg (ups3_nonneg h2 h3) (Ip_nonneg 11 _ hr0))
  have vB : ∀ B ∈ D.high, 0 ≤ κ * (ups B.L0 B.R0 * Ip 9 B.U0 D.rbar) +
      (B.strips.map fun s =>
        κ * (ups s.L s.R * (Ip 9 s.Ubar D.rbar - Ip 9 (s.Ubar + s.Dlow) D.rbar))).sum :=
    fun B hB => add_nonneg (vq B hB) (List.sum_nonneg fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact vs B hB s hs)
  have e : κ * D.value =
      (D.high.map fun B => κ * (ups B.L0 B.R0 * Ip 9 B.U0 D.rbar) +
        (B.strips.map fun s =>
          κ * (ups s.L s.R * (Ip 9 s.Ubar D.rbar - Ip 9 (s.Ubar + s.Dlow) D.rbar))).sum).sum +
      (D.low.map fun B => κ * (ups3 B.L B.R * Ip 11 B.Ubar D.rbar)).sum := by
    unfold T3Data.value
    rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
    congr 1
    congr 1
    refine List.map_congr_left fun B _ => ?_
    rw [mul_add, ← List.sum_map_mul_left]
  rw [e, ENNReal.ofReal_add (List.sum_nonneg fun x hx => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
      exact vB B hB) (List.sum_nonneg fun x hx => by
      obtain ⟨B, hB, rfl⟩ := List.mem_map.mp hx
      exact vl B hB),
    WP_T3.ofReal_list_sum_of_nonneg _ _ vB, WP_T3.ofReal_list_sum_of_nonneg _ _ vl]
  congr 1
  · refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
    obtain ⟨h1, h2, h3, hst⟩ := hP.high B hB
    rw [lintegral_add_left (mq B), WP_T3.lintegral_list_sum_fun _ _ _ fun s _ => ms s,
      ENNReal.ofReal_add (vq B hB) (List.sum_nonneg fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact vs B hB s hs), WP_T3.ofReal_list_sum_of_nonneg _ _ (vs B hB)]
    congr 1
    · simp only [hqA]
      rw [lintegral_two_mul_pow_exp 8 9 rfl (mul_nonneg hκ.le (ups_nonneg h2 h3)) h1 hr0,
        mul_assoc]
    · refine congrArg List.sum (List.map_congr_left fun s hs => ?_)
      obtain ⟨g1, g2, g3, g4⟩ := hst s hs
      simp only [hsA]
      rw [lintegral_two_mul_pow_exp_sub 8 9 rfl (mul_nonneg hκ.le (ups_nonneg g3 g4)) g1 g2
        hr0, mul_assoc]
  · refine congrArg List.sum (List.map_congr_left fun B hB => ?_)
    obtain ⟨h1, h2, h3⟩ := hP.low B hB
    simp only [hlA]
    rw [lintegral_two_mul_pow_exp 10 11 rfl (mul_nonneg hκ.le (ups3_nonneg h2 h3)) h1 hr0,
      mul_assoc]

/-! ### The bound at a fixed shape and level -/

theorem t3Pos {κ c ζ : ℝ} {z : Pt} {k : Fin 3} {D : T3Data} (hD : D.Admissible κ c k z ζ) :
    T3Pos D := by
  refine ⟨fun B hB => ?_, fun B hB => ?_⟩
  · obtain ⟨h0, h1, -, -, -, -, -, h7, -, h9, -, h11, hst, -⟩ := hD.high_ok B hB
    refine ⟨lt_of_lt_of_le (area_union3_pos _ _ _ (h0.trans_lt h1)) h11, h7, h9,
      fun s hs => ?_⟩
    obtain ⟨-, -, -, -, g5, -, g7, -, g9, g10, -⟩ := hst s hs
    exact ⟨lt_of_lt_of_le (area_union3_pos _ _ _ (h0.trans_lt h1)) g9, g10, g5, g7⟩
  · obtain ⟨h0, h1, -, -, -, -, h7, -, h9, h10, -⟩ := hD.low_ok B hB
    exact ⟨lt_of_lt_of_le (area_union3_pos _ _ _ (h0.trans h1)) h9, h7, h10⟩

/-- **The bound at a fixed shape and level for `Q_k`** (Proposition 8.15): admissible data at
`((z.1, |z.2|), ζ)` give `κ Ψ` as a lower bound of the integral over `r > r_min(ζ)` of `2κ r⁴`
times the lower limit of the conditional probabilities. -/
theorem open3_level_bound {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) (k : Fin 3)
    (ψ : Pt × ℝ → ℝ≥0∞)
    (hψ : ∀ z ∈ shapeD, ∀ ζ > 0, ψ (z, ζ) ≠ 0 →
      ∃ D : T3Data, D.Admissible κ c k z ζ ∧ ψ (z, ζ) ≤ ENNReal.ofReal D.value)
    (θ : ℝ) {z : Pt} (hz : z ∈ shapeS) {ζ : ℝ} (hζ : 0 < ζ) :
    ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ) ≤ ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
      ENNReal.ofReal (2 * κ * r ^ 4) *
        evLam (openSet3 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
  have hz' := shapeD_abs hz
  by_cases h0 : ψ ((z.1, |z.2|), ζ) = 0
  · rw [h0, mul_zero]
    exact zero_le
  obtain ⟨D, hD, hψD⟩ := hψ _ hz' ζ hζ h0
  have hmin : 0 < -c / (2 * κ * ζ) := div_pos (by linarith) (by positivity)
  have hrb : 0 < D.rbar := lt_of_lt_of_le hmin hD.rbar_ge
  calc ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ)
      ≤ ENNReal.ofReal κ * ENNReal.ofReal D.value := by gcongr
    _ = ENNReal.ofReal (κ * D.value) := (ENNReal.ofReal_mul hκ.le).symm
    _ = ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * (r ^ 4 * h3val D r)) :=
        (lintegral_h3val hκ (t3Pos hD) hrb.le).symm
    _ ≤ ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * r ^ 4) *
          evLam (openSet3 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hle := ofReal_h3val_le (θ := θ) hκ (hrb.trans hr) hz hD
        calc ENNReal.ofReal (2 * κ * (r ^ 4 * h3val D r))
            = ENNReal.ofReal (2 * κ * r ^ 4) * ENNReal.ofReal (h3val D r) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
          _ ≤ _ := by gcongr
    _ ≤ ∫⁻ r in Ioi (-c / (2 * κ * ζ)), ENNReal.ofReal (2 * κ * r ^ 4) *
          evLam (openSet3 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) :=
        lintegral_mono_set (Ioi_subset_Ioi hD.rbar_ge)

/-! ### The cells of Proposition 8.18 -/

variable {κ c : ℝ}

/-- The step function of the cells for the open vertex `k`: `Ψ_k` of the cell that contains the
point. -/
def cellFun3 (cT : T3Cells κ c) (k : Fin 3) (p : Pt × ℝ) : ℝ≥0∞ :=
  (cT.cells.map fun C => C.region.indicator (fun _ => ENNReal.ofReal (C.Ψ k)) p).sum

theorem measurableSet_region3 (C : T3Cell κ c) : MeasurableSet C.region :=
  (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ioc

theorem list_cells3_cases (k : Fin 3) :
    ∀ (L : List (T3Cell κ c)), L.Pairwise (fun C C' => Disjoint C.region C'.region) →
      ∀ p : Pt × ℝ,
        (L.map fun C => C.region.indicator (fun _ => ENNReal.ofReal (C.Ψ k)) p).sum = 0 ∨
        ∃ C ∈ L, p ∈ C.region ∧
          (L.map fun C => C.region.indicator (fun _ => ENNReal.ofReal (C.Ψ k)) p).sum =
            ENNReal.ofReal (C.Ψ k)
  | [], _, _ => Or.inl (by simp)
  | C :: L, h, p => by
    rw [List.pairwise_cons] at h
    rw [List.map_cons, List.sum_cons]
    by_cases hp : p ∈ C.region
    · have hz : (L.map fun C' => C'.region.indicator
          (fun _ => ENNReal.ofReal (C'.Ψ k)) p).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨C', hC', rfl⟩ := List.mem_map.mp hx
          exact indicator_of_notMem (fun hp' => Set.disjoint_left.mp (h.1 C' hC') hp hp') _
      exact Or.inr ⟨C, List.mem_cons_self, hp, by rw [indicator_of_mem hp, hz, add_zero]⟩
    · rw [indicator_of_notMem hp, zero_add]
      rcases list_cells3_cases k L h.2 p with h0 | ⟨C', hC', hp', hs⟩
      · exact Or.inl h0
      · exact Or.inr ⟨C', List.mem_cons_of_mem _ hC', hp', hs⟩

theorem cellFun3_adm (cT : T3Cells κ c) (k : Fin 3) :
    ∀ z ∈ shapeD, ∀ ζ > 0, cellFun3 cT k (z, ζ) ≠ 0 →
      ∃ D : T3Data, D.Admissible κ c k z ζ ∧ cellFun3 cT k (z, ζ) ≤ ENNReal.ofReal D.value := by
  intro z _ ζ _ hne
  rcases list_cells3_cases k cT.cells cT.disj (z, ζ) with h0 | ⟨C, -, hp, hs⟩
  · exact absurd h0 hne
  · obtain ⟨hz, hζ⟩ := mem_prod.mp hp
    obtain ⟨D, hD, hΨ⟩ := C.adm z hz ζ hζ k
    refine ⟨D, hD, ?_⟩
    unfold cellFun3
    rw [hs]
    exact ENNReal.ofReal_le_ofReal hΨ

theorem volume_region3 (C : T3Cell κ c) :
    volume C.region = ENNReal.ofReal C.h * ENNReal.ofReal C.h * ENNReal.ofReal (C.ζhi - C.ζlo) := by
  rw [show C.region = (Ico C.x0 (C.x0 + C.h) ×ˢ Ico C.y0 (C.y0 + C.h)) ×ˢ Ioc C.ζlo C.ζhi
    from rfl, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, Real.volume_Ioc, add_sub_cancel_left,
    add_sub_cancel_left]

theorem lintegral_cellFun3 (cT : T3Cells κ c) (k : Fin 3) :
    ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), cellFun3 cT k p =
      (cT.cells.map fun C => ENNReal.ofReal (C.Ψ k) *
        (ENNReal.ofReal C.h * ENNReal.ofReal C.h * ENNReal.ofReal (C.ζhi - C.ζlo))).sum := by
  unfold cellFun3
  rw [WP_T3.lintegral_list_sum_fun _ _ _ fun C _ =>
    measurable_const.indicator (measurableSet_region3 C)]
  congr 1
  refine List.map_congr_left fun C _ => ?_
  rw [lintegral_indicator_const (measurableSet_region3 C),
    Measure.restrict_apply (measurableSet_region3 C),
    inter_eq_left.mpr (show C.region ⊆ shapeD ×ˢ Ioi (0 : ℝ) from
      fun _ hp => ⟨C.sub hp.1, lt_trans C.ζlo_pos hp.2.1⟩), volume_region3]

/-- **The sum over the cells** (Proposition 8.18): the value of the family is at most `4πκ` times
the sum over the open vertices of the integrals of the step functions. -/
theorem ofReal_value3_le (cT : T3Cells κ c) (hκ : 0 < κ) :
    ENNReal.ofReal cT.value ≤
      ∑ k, ENNReal.ofReal (4 * Real.pi * κ) * ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), cellFun3 cT k p := by
  rw [← Finset.mul_sum]
  simp only [lintegral_cellFun3]
  unfold T3Cells.value
  rw [ENNReal.ofReal_mul (by positivity)]
  gcongr
  calc ENNReal.ofReal (cT.cells.map fun D => D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k).sum
      ≤ (cT.cells.map fun D =>
          ENNReal.ofReal (D.h ^ 2 * (D.ζhi - D.ζlo) * ∑ k, D.Ψ k)).sum :=
        WP_T3.ofReal_list_sum_le _ _
    _ ≤ (cT.cells.map fun C =>
          ENNReal.ofReal (C.Ψ 0) * (ENNReal.ofReal C.h * ENNReal.ofReal C.h *
            ENNReal.ofReal (C.ζhi - C.ζlo)) +
          ENNReal.ofReal (C.Ψ 1) * (ENNReal.ofReal C.h * ENNReal.ofReal C.h *
            ENNReal.ofReal (C.ζhi - C.ζlo)) +
          ENNReal.ofReal (C.Ψ 2) * (ENNReal.ofReal C.h * ENNReal.ofReal C.h *
            ENNReal.ofReal (C.ζhi - C.ζlo))).sum := by
        refine List.sum_le_sum fun C _ => ?_
        have hd : 0 ≤ C.ζhi - C.ζlo := by linarith [C.ζ_lt]
        rw [ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hd), ENNReal.ofReal_mul (sq_nonneg _),
          ENNReal.ofReal_pow C.h_pos.le, Fin.sum_univ_three]
        calc _ ≤ ENNReal.ofReal C.h ^ 2 * ENNReal.ofReal (C.ζhi - C.ζlo) *
              (ENNReal.ofReal (C.Ψ 0) + ENNReal.ofReal (C.Ψ 1) + ENNReal.ofReal (C.Ψ 2)) := by
              gcongr
              exact ENNReal.ofReal_add_le.trans (by gcongr; exact ENNReal.ofReal_add_le)
          _ = _ := by ring
    _ = _ := by rw [Fin.sum_univ_three, List.sum_map_add, List.sum_map_add]

/-- **`T₃`** (Propositions 8.15 and 8.18): the value of a family of cells is at most the sum over
the open vertices of the integrals of `evPhi` for the events `Q_k`. -/
theorem le_lintegral_open3 (hκ : 0 < κ) (hc : c < 0) (cT : T3Cells κ c) :
    ENNReal.ofReal cT.value ≤ ∑ k, ∫⁻ v, evPhi (openSet3 k) κ c v :=
  (ofReal_value3_le cT hκ).trans (Finset.sum_le_sum fun k _ =>
    WP_T3.le_lintegral_of_level hκ hc (evLam (openSet3 k) κ c)
      (measurable_evLam (measurableSet_openSet3 k) κ c) (cellFun3 cT k)
      fun θ _ hz _ hζ => open3_level_bound hκ hc k _ (cellFun3_adm cT k) θ hz hζ)

end WP_T45

end

end TSPConstant
