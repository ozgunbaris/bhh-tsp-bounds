/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Closed.Pieces

/-!
# Shape, size and level: Lemma 6.3 and Proposition 6.5

Helper module of `Terms/Closed` (package WP-T3). The integral of `closedPhi` over the plane
positions of the two marked points is at least `4πκ ∫_{D × (0,∞)} ψ` for every function `ψ` that
is bounded at each point by the value of admissible data (Proposition 6.5, `prop:scale`,
paper:868-903):

* the sorted region and polar coordinates (Lemma 6.3, `lem:shape`, paper:813-836, in the sorted
  form of `arch_probability.md` Section 3.3; `setLIntegral_sorted3`), then the reflection
  `(ξ, η) ↦ (ξ, -η)` (`setLIntegral_shapeS_abs`);
* the substitution `x = 2κrζ + c` (paper:878-881, `lintegral_Ioi_affine`) and Tonelli's theorem
  in `(r, ζ)` (paper:880-882);
* at a fixed shape and level, the bound `ofReal_hval_le_closedLam` for `r > r̄` and the size
  integrals `∫_{r̄}^∞ r⁴ e^{-r²U} dr = I(U, r̄)/2` (paper:897-900, `lintegral_hval`).

The change of variables is stated for any jointly measurable function `Λ` of the marked points
and the level (`le_lintegral_of_level`): its hypothesis is the bound at a fixed angle, shape and
level, which `closed_level_bound` proves for `Λ = closedLam` from admissible data. The open triples
of Propositions 8.9 and 8.15 (`T₂`, `T₃`) can use it with their own `Λ`.

The pointwise step uses admissible data chosen at each `(z, ζ)`; after it only monotonicity,
`setLIntegral_shapeS_abs` and `lintegral_prod_le` are applied, so `ψ` needs no measurability.
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist)

namespace WP_T3

/-! ### Sums over lists and lower limits of sums -/

theorem ofReal_list_sum_of_nonneg {ι : Type*} (L : List ι) (f : ι → ℝ)
    (hf : ∀ a ∈ L, 0 ≤ f a) :
    ENNReal.ofReal (L.map f).sum = (L.map fun a => ENNReal.ofReal (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have hL : 0 ≤ (L.map f).sum := List.sum_nonneg fun x hx => by
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      exact hf b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
      ENNReal.ofReal_add (hf a List.mem_cons_self) hL,
      ih fun b hb => hf b (List.mem_cons_of_mem _ hb)]

theorem measurable_list_sum_fun {α ι : Type*} [MeasurableSpace α] (L : List ι)
    (g : ι → α → ℝ≥0∞) (hg : ∀ s ∈ L, Measurable (g s)) :
    Measurable fun x => (L.map fun s => g s x).sum := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact measurable_const
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hg a List.mem_cons_self).add (ih fun s hs => hg s (List.mem_cons_of_mem _ hs))

theorem lintegral_list_sum_fun {α ι : Type*} [MeasurableSpace α] (μ : Measure α) (L : List ι)
    (g : ι → α → ℝ≥0∞) (hg : ∀ s ∈ L, Measurable (g s)) :
    ∫⁻ x, (L.map fun s => g s x).sum ∂μ = (L.map fun s => ∫⁻ x, g s x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [lintegral_add_left (hg a List.mem_cons_self),
      ih fun s hs => hg s (List.mem_cons_of_mem _ hs)]

/-- The lower limit of a sum of sequences in `ℝ≥0∞` is at least the sum of the lower limits
(Mathlib's `le_liminf_add` needs an additive group). The term packages of `famSum` add the lower
limits of the conditional expectations of the events `C`, `O_k`, `Q_k` with it. -/
theorem le_liminf_add_nat (a b : ℕ → ℝ≥0∞) :
    liminf a atTop + liminf b atTop ≤ liminf (fun i => a i + b i) atTop := by
  rw [liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat, liminf_eq_iSup_iInf_of_nat]
  refine ENNReal.iSup_add_iSup_le fun n m => ?_
  refine le_iSup_of_le (max n m) (le_iInf₂ fun i hi => add_le_add ?_ ?_)
  · exact iInf₂_le i (le_of_max_le_left hi)
  · exact iInf₂_le i (le_of_max_le_right hi)

/-! ### The size integral (paper:897-900) -/

theorem lintegral_box_term {κ U r0 : ℝ} (hκ : 0 < κ) (hU : 0 < U) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (2 * κ * (r ^ 4 * Real.exp (-(r ^ 2 * U)))) =
      ENNReal.ofReal (κ * Ip 5 U r0) := by
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * κ)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    (lintegral_pow_mul_exp_eq_Ip 4 hU hr0 : ∫⁻ r in Ioi r0,
      ENNReal.ofReal (r ^ 4 * Real.exp (-(r ^ 2 * U))) = ENNReal.ofReal (Ip 5 U r0 / 2)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem lintegral_strip_term {κ r0 : ℝ} (hκ : 0 < κ) {s : TStrip} (hU : 0 < s.Ubar)
    (hΔ : 0 ≤ s.Dlow) (hr0 : 0 ≤ r0) :
    ∫⁻ r in Ioi r0, ENNReal.ofReal (2 * κ * (r ^ 4 * gS r s)) =
      ENNReal.ofReal (κ * (Ip 5 s.Ubar r0 - Ip 5 (s.Ubar + s.Dlow) r0)) := by
  simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * κ)]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  unfold gS
  rw [(lintegral_pow_mul_exp_sub_eq_Ip 4 hU hΔ hr0 : ∫⁻ r in Ioi r0,
      ENNReal.ofReal (r ^ 4 * (Real.exp (-(r ^ 2 * s.Ubar)) *
        (1 - Real.exp (-(r ^ 2 * s.Dlow))))) =
      ENNReal.ofReal ((Ip 5 s.Ubar r0 - Ip 5 (s.Ubar + s.Dlow) r0) / 2)),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem gS_nonneg (r : ℝ) {s : TStrip} (hΔ : 0 ≤ s.Dlow) : 0 ≤ gS r s :=
  mul_nonneg (Real.exp_pos _).le
    (by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sq_nonneg r) hΔ))])

/-- **The size integral of the Poisson value** (paper:896-901): the integral over `r > r̄` of
`2κ r⁴` times the bound (6.3) is `κ Ψ`, with `Ψ` the value of the data (Definition 6.4). -/
theorem lintegral_hval {κ : ℝ} (hκ : 0 < κ) {D : TData} (hU : 0 < D.Uplus)
    (hS : ∀ i, ∀ s ∈ D.strips i, 0 < s.Ubar ∧ 0 ≤ s.Dlow) (hr0 : 0 ≤ D.rbar) :
    ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * (r ^ 4 * hval D r)) =
      ENNReal.ofReal (κ * D.value) := by
  have hpt : ∀ r : ℝ, ENNReal.ofReal (2 * κ * (r ^ 4 * hval D r)) =
      ENNReal.ofReal (2 * κ * (r ^ 4 * Real.exp (-(r ^ 2 * D.Uplus)))) +
        ∑ i, ((D.strips i).map fun s => ENNReal.ofReal (2 * κ * (r ^ 4 * gS r s))).sum := by
    intro r
    have e : 2 * κ * (r ^ 4 * hval D r) =
        2 * κ * (r ^ 4 * Real.exp (-(r ^ 2 * D.Uplus))) +
          ∑ i, ((D.strips i).map fun s => 2 * κ * (r ^ 4 * gS r s)).sum := by
      unfold hval
      simp only [mul_add, Finset.mul_sum, ← List.sum_map_mul_left]
    have hnn : ∀ i, ∀ s ∈ D.strips i, 0 ≤ 2 * κ * (r ^ 4 * gS r s) := fun i s hs =>
      mul_nonneg (by positivity) (mul_nonneg (by positivity) (gS_nonneg r (hS i s hs).2))
    rw [e, ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun i _ =>
        List.sum_nonneg fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          exact hnn i s hs),
      ENNReal.ofReal_sum_of_nonneg fun i _ => List.sum_nonneg fun x hx => by
          obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
          exact hnn i s hs]
    congr 1
    exact Finset.sum_congr rfl fun i _ => ofReal_list_sum_of_nonneg _ _ (hnn i)
  have hm0 : Measurable fun r : ℝ =>
      ENNReal.ofReal (2 * κ * (r ^ 4 * Real.exp (-(r ^ 2 * D.Uplus)))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hmS : ∀ s : TStrip, Measurable fun r : ℝ => ENNReal.ofReal (2 * κ * (r ^ 4 * gS r s)) :=
    fun s => ENNReal.measurable_ofReal.comp (by unfold gS; fun_prop)
  simp_rw [hpt]
  rw [lintegral_add_left hm0, lintegral_finsetSum _ fun i _ =>
    measurable_list_sum_fun _ _ fun s _ => hmS s, lintegral_box_term hκ hU hr0]
  have hsum : ∀ i, ∫⁻ r in Ioi D.rbar,
      ((D.strips i).map fun s => ENNReal.ofReal (2 * κ * (r ^ 4 * gS r s))).sum =
      ((D.strips i).map fun s =>
        ENNReal.ofReal (κ * (Ip 5 s.Ubar D.rbar - Ip 5 (s.Ubar + s.Dlow) D.rbar))).sum := by
    intro i
    rw [lintegral_list_sum_fun _ _ _ fun s _ => hmS s]
    congr 1
    exact List.map_congr_left fun s hs => lintegral_strip_term hκ (hS i s hs).1 (hS i s hs).2 hr0
  simp_rw [hsum]
  have hnn : ∀ i, ∀ s ∈ D.strips i,
      0 ≤ κ * (Ip 5 s.Ubar D.rbar - Ip 5 (s.Ubar + s.Dlow) D.rbar) := fun i s hs =>
    mul_nonneg hκ.le (Ip_sub_nonneg 5 (hS i s hs).1 (hS i s hs).2 hr0)
  have e : κ * D.value = κ * Ip 5 D.Uplus D.rbar +
      ∑ i, ((D.strips i).map fun s =>
        κ * (Ip 5 s.Ubar D.rbar - Ip 5 (s.Ubar + s.Dlow) D.rbar)).sum := by
    unfold TData.value
    simp only [mul_add, Finset.mul_sum, ← List.sum_map_mul_left]
  rw [e, ENNReal.ofReal_add (mul_nonneg hκ.le (Ip_nonneg 5 _ hr0)) (Finset.sum_nonneg fun i _ =>
      List.sum_nonneg fun x hx => by
        obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
        exact hnn i s hs),
    ENNReal.ofReal_sum_of_nonneg fun i _ => List.sum_nonneg fun x hx => by
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      exact hnn i s hs]
  congr 1
  exact Finset.sum_congr rfl fun i _ => (ofReal_list_sum_of_nonneg _ _ (hnn i)).symm

/-! ### Positivity of the areas of admissible data -/

theorem Uplus_pos {κ c ζ : ℝ} {z : Pt} (hz : z ∈ shapeD) {D : TData}
    (hD : D.Admissible κ c z ζ) : 0 < D.Uplus := by
  have h0 : 0 < D.tauPlus 0 := lt_of_lt_of_le (longSide_pos hz 0)
    ((hD.mu_ge 0).trans ((le_max_right _ _).trans (hD.tauPlus_ge 0)))
  exact lt_of_lt_of_le (unionArea_pos (triV z) D.tauPlus 0 h0) hD.Uplus_ge

theorem strip_pos {κ c ζ : ℝ} {z : Pt} (hz : z ∈ shapeD) {D : TData}
    (hD : D.Admissible κ c z ζ) (i : Fin 3) (s : TStrip) (hs : s ∈ D.strips i) :
    0 < s.Ubar ∧ 0 ≤ s.Dlow := by
  obtain ⟨h1, -, -, -, -, h6, h7, -⟩ := hD.strip_ok i s hs
  have hr : 0 < s.radii i i := by
    rw [radii_self]
    exact lt_of_lt_of_le (longSide_pos hz i) ((hD.mu_ge i).trans h1)
  exact ⟨lt_of_lt_of_le (unionArea_pos (triV z) (s.radii i) i hr) h6, h7⟩

/-! ### The level substitution and Tonelli's theorem in `(r, ζ)` -/

/-- The integrand in `(r, ζ)` after the substitution `x = 2κrζ + c`, at a fixed angle `θ` and
shape `z`, for a function `Λ` of the marked points and the level: zero unless `ζ > -c/(2κr)`,
that is `x > 0`. -/
def levelInt (Λ : (Fin 2 → Pt) → ℝ → ℝ≥0∞) (κ c θ : ℝ) (z : Pt) (p : ℝ × ℝ) : ℝ≥0∞ :=
  {q : ℝ × ℝ | -c / (2 * κ * q.1) < q.2}.indicator
    (fun q => ENNReal.ofReal (q.1 ^ 3) * ENNReal.ofReal (2 * κ * q.1) *
      Λ (V q.1 θ z) (2 * κ * q.1 * q.2 + c)) p

theorem measurable_levelInt {Λ : (Fin 2 → Pt) → ℝ → ℝ≥0∞}
    (hΛ : Measurable fun q : (Fin 2 → Pt) × ℝ => Λ q.1 q.2) (κ c θ : ℝ) (z : Pt) :
    Measurable (levelInt Λ κ c θ z) := by
  have h1 : Measurable fun q : ℝ × ℝ => -c / (2 * κ * q.1) := by fun_prop
  have hset : MeasurableSet {q : ℝ × ℝ | -c / (2 * κ * q.1) < q.2} :=
    measurableSet_lt h1 measurable_snd
  have h2 : Measurable fun q : ℝ × ℝ => ((V q.1 θ z, 2 * κ * q.1 * q.2 + c) :
      (Fin 2 → Pt) × ℝ) := by
    unfold V
    fun_prop
  have hlam : Measurable fun q : ℝ × ℝ => Λ (V q.1 θ z) (2 * κ * q.1 * q.2 + c) := by
    have h := hΛ.comp h2
    exact h
  have h3 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 3) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have h4 : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (2 * κ * q.1) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hF : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (q.1 ^ 3) * ENNReal.ofReal (2 * κ * q.1) *
      Λ (V q.1 θ z) (2 * κ * q.1 * q.2 + c) := (h3.mul h4).mul hlam
  exact hF.indicator hset

/-- The substitution `x = 2κrζ + c` in the level integral (paper:878-881). -/
theorem ofReal_mul_lintegral_eq (Λ : (Fin 2 → Pt) → ℝ → ℝ≥0∞) {κ c θ r : ℝ} (hκ : 0 < κ)
    (hr : 0 < r) (z : Pt) :
    ENNReal.ofReal (r ^ 3) * ∫⁻ y in Ioi (0 : ℝ), Λ (V r θ z) y =
      ∫⁻ ζ, levelInt Λ κ c θ z (r, ζ) := by
  have ha : 0 < 2 * κ * r := by positivity
  have hind : (fun ζ => levelInt Λ κ c θ z (r, ζ)) = (Ioi (-c / (2 * κ * r))).indicator
      (fun ζ => ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (2 * κ * r) *
        Λ (V r θ z) (2 * κ * r * ζ + c)) := by
    funext ζ
    simp only [levelInt, indicator, mem_ofPred_eq, mem_Ioi]
  rw [lintegral_Ioi_affine ha c, hind, lintegral_indicator measurableSet_Ioi,
    lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  ring

/-- For `ζ > 0` the level integrand at `(r, ζ)` is `2κr⁴ Λ` for `r > r_min(ζ) = -c/(2κζ)` and
zero for `0 < r ≤ r_min(ζ)`, so its integral over `r > 0` is at least that over `r > r_min(ζ)`. -/
theorem lintegral_rmin_le (Λ : (Fin 2 → Pt) → ℝ → ℝ≥0∞) {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0)
    (θ : ℝ) (z : Pt) {ζ : ℝ} (hζ : 0 < ζ) :
    ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
        ENNReal.ofReal (2 * κ * r ^ 4) * Λ (V r θ z) (2 * κ * r * ζ + c) ≤
      ∫⁻ r in Ioi (0 : ℝ), levelInt Λ κ c θ z (r, ζ) := by
  have hmin : 0 < -c / (2 * κ * ζ) := div_pos (by linarith) (by positivity)
  calc ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
        ENNReal.ofReal (2 * κ * r ^ 4) * Λ (V r θ z) (2 * κ * r * ζ + c)
      = ∫⁻ r in Ioi (-c / (2 * κ * ζ)), levelInt Λ κ c θ z (r, ζ) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
        have hr0 : 0 < r := hmin.trans hr
        have hmem : -c / (2 * κ * r) < ζ := by
          have h1 : -c / (2 * κ * ζ) < r := hr
          rw [div_lt_iff₀ (by positivity)] at h1
          rw [div_lt_iff₀ (by positivity)]
          linarith
        simp only [levelInt, indicator, mem_ofPred_eq, hmem, ↓reduceIte]
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        ring
    _ ≤ ∫⁻ r in Ioi (0 : ℝ), levelInt Λ κ c θ z (r, ζ) :=
        lintegral_mono_set (Ioi_subset_Ioi hmin.le)

/-- **Lemma 6.3 and Proposition 6.5 for a function of the marked points and the level**: if at
every angle, shape `z ∈ shapeS` and level `ζ > 0` the integral over `r > r_min(ζ)` of
`2κ r⁴ Λ(V r θ z, 2κrζ + c)` is at least `κ ψ((z.1, |z.2|), ζ)`, then the integral over the plane
positions of the marked points of `∫_{x > 0} Λ(v, x) dx` is at least `4πκ ∫_{D × (0,∞)} ψ`. The
function `ψ` needs no measurability; `Λ` must be jointly measurable. The open triples of
Propositions 8.9 and 8.15 (`T₂`, `T₃`) can use the same change of variables with their own `Λ`. -/
theorem le_lintegral_of_level {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0)
    (Λ : (Fin 2 → Pt) → ℝ → ℝ≥0∞) (hΛ : Measurable fun q : (Fin 2 → Pt) × ℝ => Λ q.1 q.2)
    (ψ : Pt × ℝ → ℝ≥0∞)
    (hψ : ∀ θ : ℝ, ∀ z ∈ shapeS, ∀ ζ > 0, ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ) ≤
      ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
        ENNReal.ofReal (2 * κ * r ^ 4) * Λ (V r θ z) (2 * κ * r * ζ + c)) :
    ENNReal.ofReal (4 * Real.pi * κ) * ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), ψ p ≤
      ∫⁻ v, ∫⁻ y in Ioi (0 : ℝ), Λ v y := by
  set φ : (Fin 2 → Pt) → ℝ≥0∞ := fun v => ∫⁻ y in Ioi (0 : ℝ), Λ v y with hφdef
  have hφ : Measurable φ := hΛ.lintegral_prod_right'
  set I := ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), ψ p with hI
  set Y := ∫⁻ z in shapeS, ∫⁻ ζ in Ioi (0 : ℝ), ψ ((z.1, |z.2|), ζ) with hY
  have hsym : 2 * I ≤ Y := by
    rw [hY, setLIntegral_shapeS_abs (fun z => ∫⁻ ζ in Ioi (0 : ℝ), ψ (z, ζ))]
    gcongr
    rw [hI, Measure.volume_eq_prod, ← Measure.prod_restrict]
    exact lintegral_prod_le ψ
  have hf : Measurable fun q : ℝ × ℝ × Pt => ENNReal.ofReal (q.1 ^ 3) * φ (V q.1 q.2.1 q.2.2) := by
    have hV : Measurable fun q : ℝ × ℝ × Pt => V q.1 q.2.1 q.2.2 := by
      unfold V
      fun_prop
    have h1 := hφ.comp hV
    have h2 : Measurable fun q : ℝ × ℝ × Pt => ENNReal.ofReal (q.1 ^ 3) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    have h3 := h2.mul h1
    exact h3
  -- the bound at a fixed angle and shape
  have hshape : ∀ θ : ℝ, ∀ z ∈ shapeS, ENNReal.ofReal κ * ∫⁻ ζ in Ioi (0 : ℝ),
      ψ ((z.1, |z.2|), ζ) ≤ ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * φ (V r θ z) := by
    intro θ z hz
    have hm := measurable_levelInt hΛ κ c θ z
    calc ENNReal.ofReal κ * ∫⁻ ζ in Ioi (0 : ℝ), ψ ((z.1, |z.2|), ζ)
        = ∫⁻ ζ in Ioi (0 : ℝ), ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ) :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ ζ in Ioi (0 : ℝ), ∫⁻ r in Ioi (0 : ℝ), levelInt Λ κ c θ z (r, ζ) :=
          setLIntegral_mono' measurableSet_Ioi fun ζ hζ =>
            (hψ θ z hz ζ hζ).trans (lintegral_rmin_le Λ hκ hc θ z hζ)
      _ ≤ ∫⁻ ζ, ∫⁻ r in Ioi (0 : ℝ), levelInt Λ κ c θ z (r, ζ) := setLIntegral_le_lintegral _ _
      _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ ζ, levelInt Λ κ c θ z (r, ζ) :=
          (lintegral_lintegral_swap (f := fun r ζ => levelInt Λ κ c θ z (r, ζ))
            hm.aemeasurable).symm
      _ = ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * φ (V r θ z) :=
          setLIntegral_congr_fun measurableSet_Ioi fun r hr =>
            (ofReal_mul_lintegral_eq Λ hκ hr z).symm
  have hsw1 : ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ z in shapeS,
      ENNReal.ofReal (r ^ 3) * φ (V r θ z) =
      ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ r in Ioi (0 : ℝ), ∫⁻ z in shapeS,
        ENNReal.ofReal (r ^ 3) * φ (V r θ z) := by
    have h1 : Measurable fun q : (ℝ × ℝ) × Pt => ((q.1.1, q.1.2, q.2) : ℝ × ℝ × Pt) := by
      fun_prop
    have h2 : Measurable fun q : (ℝ × ℝ) × Pt =>
        ENNReal.ofReal (q.1.1 ^ 3) * φ (V q.1.1 q.1.2 q.2) := by
      have h := hf.comp h1
      exact h
    have hg : Measurable fun p : ℝ × ℝ => ∫⁻ z in shapeS,
        ENNReal.ofReal (p.1 ^ 3) * φ (V p.1 p.2 z) := h2.lintegral_prod_right'
    exact lintegral_lintegral_swap (f := fun r θ => ∫⁻ z in shapeS,
      ENNReal.ofReal (r ^ 3) * φ (V r θ z)) hg.aemeasurable
  have hsw2 : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ), ∫⁻ z in shapeS,
      ENNReal.ofReal (r ^ 3) * φ (V r θ z) =
      ∫⁻ z in shapeS, ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ 3) * φ (V r θ z) := by
    intro θ
    have h1 : Measurable fun p : ℝ × Pt => ((p.1, θ, p.2) : ℝ × ℝ × Pt) := by fun_prop
    have hg : Measurable fun p : ℝ × Pt => ENNReal.ofReal (p.1 ^ 3) * φ (V p.1 θ p.2) := by
      have h := hf.comp h1
      exact h
    exact lintegral_lintegral_swap (f := fun r z =>
      ENNReal.ofReal (r ^ 3) * φ (V r θ z)) hg.aemeasurable
  have hvol : volume (Ioo (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Ioo, sub_zero]
  calc ENNReal.ofReal (4 * Real.pi * κ) * I
      = ENNReal.ofReal κ * (2 * I) * ENNReal.ofReal (2 * Real.pi) := by
        rw [show 4 * Real.pi * κ = κ * 2 * (2 * Real.pi) by ring,
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal κ * Y * ENNReal.ofReal (2 * Real.pi) := by gcongr
    _ = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ENNReal.ofReal κ * Y := by
        rw [setLIntegral_const, hvol]
    _ = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ z in shapeS,
          ENNReal.ofReal κ * ∫⁻ ζ in Ioi (0 : ℝ), ψ ((z.1, |z.2|), ζ) := by
        refine lintegral_congr fun θ => ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ z in shapeS, ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ 3) * φ (V r θ z) :=
        lintegral_mono fun θ => setLIntegral_mono' measurableSet_shapeS fun z hz => hshape θ z hz
    _ = ∫⁻ r in Ioi (0 : ℝ), ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), ∫⁻ z in shapeS,
          ENNReal.ofReal (r ^ 3) * φ (V r θ z) := by
        rw [hsw1]
        exact lintegral_congr fun θ => (hsw2 θ).symm
    _ = ∫⁻ v in sorted3, φ v := (setLIntegral_sorted3 _ hφ).symm
    _ ≤ ∫⁻ v, φ v := setLIntegral_le_lintegral _ _

/-! ### The closed triples -/

/-- **The bound at a fixed shape and level for the closed triples** (proof of Proposition 6.5,
paper:886-901): admissible data at `((z.1, |z.2|), ζ)` give `κ Ψ` as a lower bound of the integral
over `r > r_min(ζ)` of `2κ r⁴ closedLam`, through `ofReal_hval_le_closedLam` for `r > r̄` and the
size integrals `lintegral_hval`. -/
theorem closed_level_bound {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) (ψ : Pt × ℝ → ℝ≥0∞)
    (hψ : ∀ z ∈ shapeD, ∀ ζ > 0, ψ (z, ζ) ≠ 0 →
      ∃ D : TData, D.Admissible κ c z ζ ∧ ψ (z, ζ) ≤ ENNReal.ofReal D.value)
    (θ : ℝ) {z : Pt} (hz : z ∈ shapeS) {ζ : ℝ} (hζ : 0 < ζ) :
    ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ) ≤ ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
      ENNReal.ofReal (2 * κ * r ^ 4) * closedLam κ c (V r θ z) (2 * κ * r * ζ + c) := by
  have hz' : ((z.1, |z.2|) : Pt) ∈ shapeD := by
    rw [shapeS_eq] at hz
    exact ⟨abs_nonneg _, hz.1.le, by rw [sq_abs]; exact hz.2.le⟩
  by_cases h0 : ψ ((z.1, |z.2|), ζ) = 0
  · rw [h0, mul_zero]
    exact zero_le
  obtain ⟨D, hD, hψD⟩ := hψ _ hz' ζ hζ h0
  have hmin : 0 < -c / (2 * κ * ζ) := div_pos (by linarith) (by positivity)
  have hrb : 0 < D.rbar := lt_of_lt_of_le hmin hD.rbar_ge
  calc ENNReal.ofReal κ * ψ ((z.1, |z.2|), ζ)
      ≤ ENNReal.ofReal κ * ENNReal.ofReal D.value := by gcongr
    _ = ENNReal.ofReal (κ * D.value) := (ENNReal.ofReal_mul hκ.le).symm
    _ = ∫⁻ r in Ioi D.rbar, ENNReal.ofReal (2 * κ * (r ^ 4 * hval D r)) :=
        (lintegral_hval hκ (Uplus_pos hz' hD) (strip_pos hz' hD) hrb.le).symm
    _ ≤ ∫⁻ r in Ioi D.rbar,
          ENNReal.ofReal (2 * κ * r ^ 4) * closedLam κ c (V r θ z) (2 * κ * r * ζ + c) := by
        refine setLIntegral_mono' measurableSet_Ioi fun r hr => ?_
        have hle := ofReal_hval_le_closedLam (θ := θ) hκ (hrb.trans hr) hz hD
        calc ENNReal.ofReal (2 * κ * (r ^ 4 * hval D r))
            = ENNReal.ofReal (2 * κ * r ^ 4) * ENNReal.ofReal (hval D r) := by
              rw [← ENNReal.ofReal_mul (by positivity)]
              congr 1
              ring
          _ ≤ _ := by gcongr
    _ ≤ ∫⁻ r in Ioi (-c / (2 * κ * ζ)),
          ENNReal.ofReal (2 * κ * r ^ 4) * closedLam κ c (V r θ z) (2 * κ * r * ζ + c) :=
        lintegral_mono_set (Ioi_subset_Ioi hD.rbar_ge)

/-- **Lemma 6.3 and Proposition 6.5 for `closedPhi`**: the integral over the plane positions of the
two marked points of the lower limit of the conditional expectations is at least
`4πκ ∫_{D × (0,∞)} ψ`. -/
theorem le_lintegral_closedPhi {κ c : ℝ} (hκ : 0 < κ) (hc : c < 0) (ψ : Pt × ℝ → ℝ≥0∞)
    (hψ : ∀ z ∈ shapeD, ∀ ζ > 0, ψ (z, ζ) ≠ 0 →
      ∃ D : TData, D.Admissible κ c z ζ ∧ ψ (z, ζ) ≤ ENNReal.ofReal D.value) :
    ENNReal.ofReal (4 * Real.pi * κ) * ∫⁻ p in shapeD ×ˢ Ioi (0 : ℝ), ψ p ≤
      ∫⁻ v, closedPhi κ c v :=
  le_lintegral_of_level hκ hc (closedLam κ c) (measurable_closedLam κ c) ψ
    fun θ _ hz _ hζ => closed_level_bound hκ hc ψ hψ θ hz hζ

end WP_T3

end

end TSPConstant
