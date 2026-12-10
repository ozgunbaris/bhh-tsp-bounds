/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Open1.Pieces

/-!
# The open triples of the first kind: `T₂`

Owned by WP-T45 (BLUEPRINT.md Section 4.1): the `T₂` part of `le_liminf_famSum` (Proposition 8.9
`prop:scale2` with the cells of Proposition 8.12 `prop:cells2`). The skeleton has no frozen
declaration here.

Proof (`arch_probability.md` Section 5.5, `paper_prob.md` Section 2.5), in the helper modules below
`Terms/Open1/`:

1. `Open1/Basic`: the triple term on the event `O_k` with the sorted labelling is a functional of
   ordered triples; `famF` adds the closed term and the terms of `O_k` and `Q_k`, and its sum over
   the ordered triples is at most `famSum` (Lemma 8.48); layer cake in the level and Fatou's lemma
   give `evPhi`, the integral over the levels of the lower limit of the conditional probabilities.
2. `Open1/Bridge`: at the marked points the counts of free points in disks are the numbers of
   outside points within the radii, and the counts of the quadrant event put the triple in `O_k`
   with the level conditions (8.5).
3. `Open1/Pieces`: the quadrant and the strips of Proposition 8.9 are disjoint count events inside
   the event, with the limits of Lemmas 8.7 and 8.8 and the areas scaled by `r²`.
4. Here: the size integral `I₇` (`lintegral_h2val`), the level bound at each shape and level
   (`open2_level_bound`), the change of variables of Lemma 6.3 (WP-T3's `le_lintegral_of_level`),
   and the step functions of the cells (`cellFun2`, Proposition 8.12, paper:1513).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T45

/-! ### The size integrals -/

theorem lintegral_two_mul_pow_exp {a U r0 : ℝ} (n p : ℕ) (hp : n + 1 = p) (ha : 0 ≤ a)
    (hU : 0 < U) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (2 * a * (r ^ n * Real.exp (-(r ^ 2 * U)))) =
      ENNReal.ofReal (a * Ip p U r0) := by
  subst hp
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_pow_mul_exp_eq_Ip n hU hr0,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem lintegral_two_mul_pow_exp_sub {a U Δ r0 : ℝ} (n p : ℕ) (hp : n + 1 = p) (ha : 0 ≤ a)
    (hU : 0 < U) (hΔ : 0 ≤ Δ) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (2 * a * (r ^ n *
        (Real.exp (-(r ^ 2 * U)) * (1 - Real.exp (-(r ^ 2 * Δ)))))) =
      ENNReal.ofReal (a * (Ip p U r0 - Ip p (U + Δ) r0)) := by
  subst hp
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * a)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_pow_mul_exp_sub_eq_Ip n hU hΔ hr0, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **The size integral of Proposition 8.9** (paper:1436-1438): the integral over `r > r̄` of
`2κ r⁴` times the Poisson value `h2val D r` is `κ` times the bracket of the data. -/
theorem lintegral_h2val {κ : ℝ} (hκ : 0 < κ) {D : T2Data} (hU : 0 < D.U0) (hL0 : 0 ≤ D.L0)
    (hS : ∀ s ∈ D.strips, 0 < s.Ubar ∧ 0 ≤ s.L ∧ 0 ≤ s.Dlow ∧ 0 ≤ s.Lring)
    (hr0 : 0 ≤ D.rbar) :
    ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * (r ^ 4 * h2val D r)) =
      ENNReal.ofReal (κ * D.value) := by
  set A : ℝ → ℝ := fun r => 2 * (κ * D.L0) * (r ^ 6 * Real.exp (-(r ^ 2 * D.U0))) with hA
  set B : T2Strip → ℝ → ℝ := fun s r => 2 * (κ * s.L) * (r ^ 6 *
    (Real.exp (-(r ^ 2 * s.Ubar)) * (1 - Real.exp (-(r ^ 2 * s.Dlow))))) with hB
  set C : T2Strip → ℝ → ℝ := fun s r => 2 * (κ * s.Lring) * (r ^ 6 *
    Real.exp (-(r ^ 2 * s.Ubar))) with hC
  have hA0 : ∀ r, 0 ≤ A r := fun r => by
    simp only [hA]
    have := Real.exp_pos (-(r ^ 2 * D.U0))
    positivity
  have hB0 : ∀ s ∈ D.strips, ∀ r, 0 ≤ B s r := fun s hs r => by
    simp only [hB]
    have h1 := WP_P5b.one_sub_exp_neg_nonneg (mul_nonneg (sq_nonneg r) (hS s hs).2.2.1)
    have h2 := Real.exp_pos (-(r ^ 2 * s.Ubar))
    have h3 := (hS s hs).2.1
    positivity
  have hC0 : ∀ s ∈ D.strips, ∀ r, 0 ≤ C s r := fun s hs r => by
    simp only [hC]
    have h2 := Real.exp_pos (-(r ^ 2 * s.Ubar))
    have h3 := (hS s hs).2.2.2
    positivity
  have hpt : ∀ r : ℝ, ENNReal.ofReal (2 * κ * (r ^ 4 * h2val D r)) =
      ENNReal.ofReal (A r) +
        (D.strips.map fun s => ENNReal.ofReal (B s r) + ENNReal.ofReal (C s r)).sum := by
    intro r
    have e : 2 * κ * (r ^ 4 * h2val D r) = A r + (D.strips.map fun s => B s r + C s r).sum := by
      unfold h2val
      rw [mul_add, mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
      congr 1
      · simp only [hA]
        ring
      · congr 1
        refine List.map_congr_left fun s _ => ?_
        simp only [hB, hC, g2Strip]
        ring
    rw [e, ENNReal.ofReal_add (hA0 r) (List.sum_nonneg fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact add_nonneg (hB0 s hs r) (hC0 s hs r)),
      WP_T3.ofReal_list_sum_of_nonneg _ _ fun s hs => add_nonneg (hB0 s hs r) (hC0 s hs r)]
    refine congrArg _ (congrArg List.sum (List.map_congr_left fun s hs => ?_))
    exact ENNReal.ofReal_add (hB0 s hs r) (hC0 s hs r)
  have mA : Measurable fun r => ENNReal.ofReal (A r) :=
    ENNReal.measurable_ofReal.comp (by simp only [hA]; fun_prop)
  have mB : ∀ s, Measurable fun r => ENNReal.ofReal (B s r) := fun s =>
    ENNReal.measurable_ofReal.comp (by simp only [hB]; fun_prop)
  have mC : ∀ s, Measurable fun r => ENNReal.ofReal (C s r) := fun s =>
    ENNReal.measurable_ofReal.comp (by simp only [hC]; fun_prop)
  have mBC : ∀ s, Measurable fun r => ENNReal.ofReal (B s r) + ENNReal.ofReal (C s r) :=
    fun s => (mB s).add (mC s)
  simp_rw [hpt]
  rw [lintegral_add_left mA, WP_T3.lintegral_list_sum_fun _ _ _ fun s _ => mBC s]
  have hlA : ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (A r) =
      ENNReal.ofReal (κ * D.L0 * Ip 7 D.U0 D.rbar) := by
    simp only [hA]
    rw [lintegral_two_mul_pow_exp 6 7 rfl (mul_nonneg hκ.le hL0) hU hr0]
  have hlS : ∀ s ∈ D.strips, ∫⁻ r in Ioi D.rbar, (ENNReal.ofReal (B s r) + ENNReal.ofReal (C s r)) =
      ENNReal.ofReal (κ * (s.L * (Ip 7 s.Ubar D.rbar - Ip 7 (s.Ubar + s.Dlow) D.rbar) +
        s.Lring * Ip 7 s.Ubar D.rbar)) := by
    intro s hs
    obtain ⟨h1, h2, h3, h4⟩ := hS s hs
    rw [lintegral_add_left (mB s)]
    simp only [hB, hC]
    rw [lintegral_two_mul_pow_exp_sub 6 7 rfl (mul_nonneg hκ.le h2) h1 h3 hr0,
      lintegral_two_mul_pow_exp 6 7 rfl (mul_nonneg hκ.le h4) h1 hr0,
      ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hκ.le h2) (Ip_sub_nonneg 7 h1 h3 hr0))
        (mul_nonneg (mul_nonneg hκ.le h4) (Ip_nonneg 7 _ hr0))]
    congr 1
    ring
  rw [hlA, List.map_congr_left hlS]
  have hnn : ∀ s ∈ D.strips, 0 ≤ κ * (s.L * (Ip 7 s.Ubar D.rbar - Ip 7 (s.Ubar + s.Dlow) D.rbar) +
      s.Lring * Ip 7 s.Ubar D.rbar) := fun s hs => by
    obtain ⟨h1, h2, h3, h4⟩ := hS s hs
    exact mul_nonneg hκ.le (add_nonneg (mul_nonneg h2 (Ip_sub_nonneg 7 h1 h3 hr0))
      (mul_nonneg h4 (Ip_nonneg 7 _ hr0)))
  have e : κ * D.value = κ * D.L0 * Ip 7 D.U0 D.rbar +
      (D.strips.map fun s => κ * (s.L * (Ip 7 s.Ubar D.rbar - Ip 7 (s.Ubar + s.Dlow) D.rbar) +
        s.Lring * Ip 7 s.Ubar D.rbar)).sum := by
    unfold T2Data.value
    rw [mul_add, ← List.sum_map_mul_left, mul_assoc]
  rw [e, ENNReal.ofReal_add (mul_nonneg (mul_nonneg hκ.le hL0) (Ip_nonneg 7 _ hr0))
      (List.sum_nonneg fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact hnn s hs),
    WP_T3.ofReal_list_sum_of_nonneg _ _ hnn]

/-! ### The bound at a fixed shape and level -/

theorem U0_pos {κ c ζ : ℝ} {z : Pt} (hz : z ∈ shapeD) {k : Fin 3} {D : T2Data}
    (hD : D.Admissible κ c k z ζ) : 0 < D.U0 :=
  lt_of_lt_of_le (area_union3_pos _ _ _ (longSide_pos hz k)) hD.U0_ge

theorem strip2_pos {κ c ζ : ℝ} {z : Pt} (hz : z ∈ shapeD) {k : Fin 3} {D : T2Data}
    (hD : D.Admissible κ c k z ζ) :
    ∀ s ∈ D.strips, 0 < s.Ubar ∧ 0 ≤ s.L ∧ 0 ≤ s.Dlow ∧ 0 ≤ s.Lring := by
  intro s hs
  obtain ⟨-, -, -, -, h5, h6, -, h8, -, h10, -⟩ := hD.strip_ok s hs
  exact ⟨lt_of_lt_of_le (area_union3_pos _ _ _ (longSide_pos hz k)) h5, h6, h8, h10⟩

/-- **The bound at a fixed shape and level for `O_k`** (Proposition 8.9): admissible data at
`((z.1, |z.2|), ζ)` give `κ Ψ` as a lower bound of the integral over `r > r_min(ζ)` of
`2κ r⁴` times the lower limit of the conditional probabilities. -/
theorem open2_level_bound {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) (k : Fin 3)
    (ψ : Pt × ℝ → ℝ≥0∞)
    (hψ : ∀ z ∈ shapeD, ∀ ζ > 0, ψ (z, ζ) ≠ 0 →
      ∃ D : T2Data, D.Admissible κ c k z ζ ∧ ψ (z, ζ) ≤ ENNReal.ofReal D.value)
    (θ : ℝ) {z : Pt} (hz : z ∈ shapeS) {ζ : ℝ} (hζ : 0 < ζ) :
    ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ) ≤ ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
      ENNReal.ofReal (2 * κ * r ^ 4) *
        evLam (openSet2 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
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
    _ = ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * (r ^ 4 * h2val D r)) :=
        (lintegral_h2val hκ (U0_pos hz' hD) hD.L0_le.1 (strip2_pos hz' hD) hrb.le).symm
    _ ≤ ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * r ^ 4) *
          evLam (openSet2 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hle := ofReal_h2val_le (θ := θ) hκ (hrb.trans hr) hz hD
        calc ENNReal.ofReal (2 * κ * (r ^ 4 * h2val D r))
            = ENNReal.ofReal (2 * κ * r ^ 4) * ENNReal.ofReal (h2val D r) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
          _ ≤ _ := by gcongr
    _ ≤ ∫⁻ r in Ioi (-c / (2 * κ * ζ)), ENNReal.ofReal (2 * κ * r ^ 4) *
          evLam (openSet2 k) κ c (WP_T3.V r θ z) (2 * κ * r * ζ + c) :=
        lintegral_mono_set (Ioi_subset_Ioi hD.rbar_ge)

/-! ### The cells of Proposition 8.12 -/

variable {κ c : ℝ}

/-- The step function of the cells for the open vertex `k`: `Ψ_k` of the cell that contains the
point. -/
def cellFun2 (cT : T2Cells κ c) (k : Fin 3) (p : Pt × ℝ) : ℝ≥0∞ :=
  (cT.cells.map fun C => C.region.indicator (fun _ => ENNReal.ofReal (C.Ψ k)) p).sum

theorem measurableSet_region2 (C : T2Cell κ c) : MeasurableSet C.region :=
  (measurableSet_Ico.prod measurableSet_Ico).prod measurableSet_Ioc

theorem list_cells2_cases (k : Fin 3) :
    ∀ (L : List (T2Cell κ c)), L.Pairwise (fun C C' => Disjoint C.region C'.region) →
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
      rcases list_cells2_cases k L h.2 p with h0 | ⟨C', hC', hp', hs⟩
      · exact Or.inl h0
      · exact Or.inr ⟨C', List.mem_cons_of_mem _ hC', hp', hs⟩

theorem cellFun2_adm (cT : T2Cells κ c) (k : Fin 3) :
    ∀ z ∈ shapeD, ∀ ζ > 0, cellFun2 cT k (z, ζ) ≠ 0 →
      ∃ D : T2Data, D.Admissible κ c k z ζ ∧ cellFun2 cT k (z, ζ) ≤ ENNReal.ofReal D.value := by
  intro z _ ζ _ hne
  rcases list_cells2_cases k cT.cells cT.disj (z, ζ) with h0 | ⟨C, -, hp, hs⟩
  · exact absurd h0 hne
  · obtain ⟨hz, hζ⟩ := mem_prod.mp hp
    obtain ⟨D, hD, hΨ⟩ := C.adm z hz ζ hζ k
    refine ⟨D, hD, ?_⟩
    unfold cellFun2
    rw [hs]
    exact ENNReal.ofReal_le_ofReal hΨ

theorem volume_region2 (C : T2Cell κ c) :
    volume C.region = ENNReal.ofReal C.h * ENNReal.ofReal C.h * ENNReal.ofReal (C.ζhi - C.ζlo) := by
  rw [show C.region = (Ico C.x0 (C.x0 + C.h) ×ˢ Ico C.y0 (C.y0 + C.h)) ×ˢ Ioc C.ζlo C.ζhi
    from rfl, Measure.volume_eq_prod, Measure.prod_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_Ico, Real.volume_Ico, Real.volume_Ioc, add_sub_cancel_left,
    add_sub_cancel_left]

theorem lintegral_cellFun2 (cT : T2Cells κ c) (k : Fin 3) :
    ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), cellFun2 cT k p =
      (cT.cells.map fun C => ENNReal.ofReal (C.Ψ k) *
        (ENNReal.ofReal C.h * ENNReal.ofReal C.h * ENNReal.ofReal (C.ζhi - C.ζlo))).sum := by
  unfold cellFun2
  rw [WP_T3.lintegral_list_sum_fun _ _ _ fun C _ =>
    measurable_const.indicator (measurableSet_region2 C)]
  congr 1
  refine List.map_congr_left fun C _ => ?_
  rw [lintegral_indicator_const (measurableSet_region2 C),
    Measure.restrict_apply (measurableSet_region2 C),
    inter_eq_left.mpr (show C.region ⊆ shapeD ×ˢ Ioi (0 : ℝ) from
      fun _ hp => ⟨C.sub hp.1, lt_trans C.ζlo_pos hp.2.1⟩), volume_region2]

/-- **The sum over the cells** (Proposition 8.12, paper:1513): the value of the family is at most
`4πκ` times the sum over the open vertices of the integrals of the step functions. -/
theorem ofReal_value2_le (cT : T2Cells κ c) (hκ : 0 < κ) :
    ENNReal.ofReal cT.value ≤
      ∑ k, ENNReal.ofReal (4 * Real.pi * κ) * ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), cellFun2 cT k p := by
  rw [← Finset.mul_sum]
  simp only [lintegral_cellFun2]
  unfold T2Cells.value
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


/-- **`T₂`** (Propositions 8.9 and 8.12): the value of a family of cells is at most the sum over
the open vertices of the integrals of `evPhi` for the events `O_k`. -/
theorem le_lintegral_open2 (hκ : 0 < κ) (hc : c < 0) (cT : T2Cells κ c) :
    ENNReal.ofReal cT.value ≤ ∑ k, ∫⁻ v, evPhi (openSet2 k) κ c v :=
  (ofReal_value2_le cT hκ).trans (Finset.sum_le_sum fun k _ =>
    WP_T3.le_lintegral_of_level hκ hc (evLam (openSet2 k) κ c)
      (measurable_evLam (measurableSet_openSet2 k) κ c) (cellFun2 cT k)
      fun θ _ hz _ hζ => open2_level_bound hκ hc k _ (cellFun2_adm cT k) θ hz hζ)

end WP_T45

end

end TSPConstant
