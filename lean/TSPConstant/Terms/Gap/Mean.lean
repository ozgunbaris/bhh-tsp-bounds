/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Terms.Gap.Combine

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TSPConstant

noncomputable section

open BHHBounds (Pt euclidDist euclidNorm)

namespace WP_T6

/-! ### The functionals of `P_n(C)` and `E_n[N_ξ; C]` -/

/-- The indicator of the cell `C` at the index of a one-index tuple (`P_n(C)`). -/
def Gf (C : GapCell) (n : ℕ) (x : Fin n → Tor) (t : Tuple 0 n) : ℝ≥0∞ :=
  {x : Fin n → Tor | trip (Dn x) (t 0) ∈ C.box}.indicator 1 x

/-- The indicator of the cell `C` at `t 0` and of a gap below `ξ` from `t 0` to `t 1`
(`E_n[N_ξ; C]`). -/
def Ff (κ c ξ : ℝ) (C : GapCell) (n : ℕ) (x : Fin n → Tor) (t : Tuple 1 n) : ℝ≥0∞ :=
  {x : Fin n → Tor | trip (Dn x) (t 0) ∈ C.box ∧
    gap (Dn x) (pot κ c (Dn x)) (t 0) (t 1) < ξ}.indicator 1 x

theorem measurable_trip {n : ℕ} (i : Fin n) : Measurable fun x : Fin n → Tor => trip (Dn x) i :=
  (measurable_kth_Dn 1 i).prodMk ((measurable_kth_Dn 2 i).prodMk (measurable_third_Dn i))

theorem measurableSet_box (C : GapCell) : MeasurableSet C.box :=
  measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)

theorem measurableSet_cell (C : GapCell) {n : ℕ} (i : Fin n) :
    MeasurableSet {x : Fin n → Tor | trip (Dn x) i ∈ C.box} :=
  measurable_trip i (measurableSet_box C)

theorem measurableSet_cellGap (κ c ξ : ℝ) (C : GapCell) {n : ℕ} (i j : Fin n) :
    MeasurableSet {x : Fin n → Tor | trip (Dn x) i ∈ C.box ∧
      gap (Dn x) (pot κ c (Dn x)) i j < ξ} :=
  (measurableSet_cell C i).inter (measurableSet_lt (measurable_gap_Dn κ c i j) measurable_const)

theorem trip_Dn_comp_perm {n : ℕ} (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    trip (Dn (x ∘ σ)) i = trip (Dn x) (σ i) := by
  simp only [trip, kth_Dn_comp_perm, third_Dn_comp_perm]

theorem Gf_perm (C : GapCell) : ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 0 n),
    Gf C n (x ∘ σ) t = Gf C n x (t.trans σ.toEmbedding) := by
  intro n x σ t
  classical
  simp only [Gf, Set.indicator_apply, Set.mem_ofPred_eq, trip_Dn_comp_perm,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Pi.one_apply]

theorem Gf_trans (C : GapCell) : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple 0 n),
    Gf C n (fun i => x i + a) t = Gf C n x t := by
  intro n x a t
  classical
  simp only [Gf, Set.indicator_apply, Set.mem_ofPred_eq, Dn_add_const, Pi.one_apply]

theorem Gf_meas (C : GapCell) : ∀ n (t : Tuple 0 n), Measurable fun x => Gf C n x t :=
  fun _ t => measurable_const.indicator (measurableSet_cell C (t 0))

theorem Ff_perm (κ c ξ : ℝ) (C : GapCell) :
    ∀ n (x : Fin n → Tor) (σ : Equiv.Perm (Fin n)) (t : Tuple 1 n),
      Ff κ c ξ C n (x ∘ σ) t = Ff κ c ξ C n x (t.trans σ.toEmbedding) := by
  intro n x σ t
  classical
  simp only [Ff, Set.indicator_apply, Set.mem_ofPred_eq, trip_Dn_comp_perm, gap_Dn_comp_perm,
    Function.Embedding.trans_apply, Equiv.coe_toEmbedding, Pi.one_apply]

theorem Ff_trans (κ c ξ : ℝ) (C : GapCell) : ∀ n (x : Fin n → Tor) (a : Tor) (t : Tuple 1 n),
    Ff κ c ξ C n (fun i => x i + a) t = Ff κ c ξ C n x t := by
  intro n x a t
  classical
  simp only [Ff, Set.indicator_apply, Set.mem_ofPred_eq, Dn_add_const, Pi.one_apply]

theorem Ff_meas (κ c ξ : ℝ) (C : GapCell) :
    ∀ n (t : Tuple 1 n), Measurable fun x => Ff κ c ξ C n x t :=
  fun _ t => measurable_const.indicator (measurableSet_cellGap κ c ξ C (t 0) (t 1))

/-! ### Sums over tuples -/

theorem sum_tuple_zero {n : ℕ} (f : Fin n → ℝ≥0∞) : ∑ t : Tuple 0 n, f (t 0) = ∑ v, f v := by
  have : Unique (Fin (0 + 1)) := inferInstanceAs (Unique (Fin 1))
  refine Fintype.sum_equiv Equiv.embeddingUnique _ _ fun t => ?_
  have h0 : (Equiv.embeddingUnique t : Fin n) = t 0 := by
    simp only [Equiv.embeddingUnique, Equiv.coe_fn_mk]
    exact congrArg t (Subsingleton.elim _ _)
  rw [h0]

theorem sum_tuple_one {n : ℕ} (f : Fin n → Fin n → ℝ≥0∞) :
    ∑ t : Tuple 1 n, f (t 0) (t 1) = ∑ v, ∑ p, if p ≠ v then f v p else 0 := by
  rw [← Fintype.sum_prod_type' (fun v p => if p ≠ v then f v p else 0),
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun t _ => (t 0, t 1)) (fun t _ => ?_) (fun t₁ _ t₂ _ h => ?_)
    (fun q hq => ?_) (fun t _ => rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact t.injective.ne (by decide)
  · simp only [Prod.mk.injEq] at h
    refine Function.Embedding.ext fun k => ?_
    fin_cases k
    exacts [h.1, h.2]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨⟨![q.1, q.2], fun i j hij => ?_⟩, Finset.mem_univ _, ?_⟩
    · fin_cases i <;> fin_cases j <;> simp_all
    · rfl

theorem indicator_one_eq_ofReal {α : Type*} (S : Set α) (x : α) [Decidable (x ∈ S)] :
    S.indicator (1 : α → ℝ≥0∞) x = ENNReal.ofReal (if x ∈ S then 1 else 0) := by
  by_cases h : x ∈ S <;> simp [h]

open Classical in
theorem sum_Gf (C : GapCell) {n : ℕ} (x : Fin n → Tor) :
    ∑ t : Tuple 0 n, Gf C n x t =
      ENNReal.ofReal (∑ v, if trip (Dn x) v ∈ C.box then 1 else 0) := by
  rw [ENNReal.ofReal_sum_of_nonneg fun v _ => by split_ifs <;> norm_num]
  calc ∑ t : Tuple 0 n, Gf C n x t
      = ∑ t : Tuple 0 n, (fun v => ENNReal.ofReal
          (if trip (Dn x) v ∈ C.box then 1 else 0)) (t 0) :=
        Finset.sum_congr rfl fun t _ => indicator_one_eq_ofReal _ _
    _ = _ := sum_tuple_zero (fun v => ENNReal.ofReal (if trip (Dn x) v ∈ C.box then 1 else 0))

open Classical in
theorem sum_Ff (κ c ξ : ℝ) (C : GapCell) {n : ℕ} (x : Fin n → Tor) :
    ∑ t : Tuple 1 n, Ff κ c ξ C n x t =
      ENNReal.ofReal (∑ v, (if trip (Dn x) v ∈ C.box then 1 else 0) *
        Ncount (Dn x) (pot κ c (Dn x)) ξ v) := by
  classical
  have hN : ∀ v, 0 ≤ Ncount (Dn x) (pot κ c (Dn x)) ξ v := fun v => Nat.cast_nonneg _
  rw [ENNReal.ofReal_sum_of_nonneg fun v _ => by split_ifs <;> simp [hN v]]
  have h := sum_tuple_one (fun v p => {x : Fin n → Tor | trip (Dn x) v ∈ C.box ∧
    gap (Dn x) (pot κ c (Dn x)) v p < ξ}.indicator (1 : (Fin n → Tor) → ℝ≥0∞) x)
  rw [show (∑ t : Tuple 1 n, Ff κ c ξ C n x t) = _ from h]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases hv : trip (Dn x) v ∈ C.box
  · simp only [hv, ↓reduceIte, one_mul, Ncount, Set.indicator_apply, Set.mem_ofPred_eq, true_and,
      Pi.one_apply, ENNReal.ofReal_natCast]
    rw [← Finset.sum_boole]
    exact Finset.sum_congr rfl fun p _ => by
      by_cases h1 : p ≠ v <;> by_cases h2 : gap (Dn x) (pot κ c (Dn x)) v p < ξ <;> simp [h1, h2]
  · simp [hv]

/-! ### The finite-n inequality of (8.15) -/

/-- `P_n(C)` as the mean per point of the cell indicators. -/
def Pn (C : GapCell) (n : ℕ) : ℝ≥0∞ := (∫⁻ x, ∑ t : Tuple 0 n, Gf C n x t ∂torPi n) / n

/-- `E_n[N_ξ; C]` as the mean per point of the counts on the cell. -/
def Qn (κ c ξ : ℝ) (C : GapCell) (n : ℕ) : ℝ≥0∞ :=
  (∫⁻ x, ∑ t : Tuple 1 n, Ff κ c ξ C n x t ∂torPi n) / n

theorem measurable_sum_Gf (C : GapCell) (n : ℕ) :
    Measurable fun x : Fin n → Tor => ∑ t : Tuple 0 n, Gf C n x t :=
  Finset.measurable_sum _ fun t _ => Gf_meas C n t

theorem measurable_sum_Ff (κ c ξ : ℝ) (C : GapCell) (n : ℕ) :
    Measurable fun x : Fin n → Tor => ∑ t : Tuple 1 n, Ff κ c ξ C n x t :=
  Finset.measurable_sum _ fun t _ => Ff_meas κ c ξ C n t

/-- The pointwise inequality in `ℝ≥0∞`: sums of products of `ofReal` from a real inequality. -/
theorem ennreal_ineq {J E V : Type*} [Fintype J] [Fintype E] [Fintype V] (w : J → E → ℝ)
    (hw : ∀ j e, 0 ≤ w j e) (c : E → V → ℝ) (hc : ∀ e v, 0 ≤ c e v) (N : J → V → ℝ)
    (hN : ∀ j v, 0 ≤ N j v) (A : ℝ)
    (hpt : ∑ v, ∑ j, ∑ e, w j e * c e v ≤ A + ∑ v, ∑ j, ∑ e, w j e / 2 * (c e v * N j v)) :
    ∑ j, ∑ e, ENNReal.ofReal (w j e) * ENNReal.ofReal (∑ v, c e v) ≤
      ENNReal.ofReal A + ∑ j, ∑ e, ENNReal.ofReal (w j e / 2) *
        ENNReal.ofReal (∑ v, c e v * N j v) := by
  have hcomm : ∀ F : V → J → E → ℝ, ∑ v, ∑ j, ∑ e, F v j e = ∑ j, ∑ e, ∑ v, F v j e := by
    intro F
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have hnnL : ∀ j e, 0 ≤ w j e * ∑ v, c e v := fun j e =>
    mul_nonneg (hw j e) (Finset.sum_nonneg fun v _ => hc e v)
  have hnnR : ∀ j e, 0 ≤ w j e / 2 * ∑ v, c e v * N j v := fun j e =>
    mul_nonneg (by linarith [hw j e]) (Finset.sum_nonneg fun v _ => mul_nonneg (hc e v) (hN j v))
  have eL : ∑ j, ∑ e, ENNReal.ofReal (w j e) * ENNReal.ofReal (∑ v, c e v) =
      ENNReal.ofReal (∑ v, ∑ j, ∑ e, w j e * c e v) := by
    rw [hcomm, ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun e _ => by
      rw [← Finset.mul_sum]; exact hnnL j e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by rw [← Finset.mul_sum]; exact hnnL j e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (hw j e)]
  have eR : ∑ j, ∑ e, ENNReal.ofReal (w j e / 2) * ENNReal.ofReal (∑ v, c e v * N j v) =
      ENNReal.ofReal (∑ v, ∑ j, ∑ e, w j e / 2 * (c e v * N j v)) := by
    rw [hcomm, ENNReal.ofReal_sum_of_nonneg fun j _ => Finset.sum_nonneg fun e _ => by
      rw [← Finset.mul_sum]; exact hnnR j e]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun e _ => by rw [← Finset.mul_sum]; exact hnnR j e]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum, ENNReal.ofReal_mul (by linarith [hw j e])]
  rw [eL, eR]
  exact (ENNReal.ofReal_le_ofReal hpt).trans ENNReal.ofReal_add_le

/-- **The finite-n form of (8.15)** before the limit: for weights in `[0, ξ_j - ξ_{j-1}]`,
`∑ w P_n(C) ≤ (1/2) E_n[A] + ∑ (w/2) E_n[N_ξ; C]` (Lemma 8.21(b), (c)). -/
theorem perPoint_ineq {κ c : ℝ} {n : ℕ} (hn : 3 ≤ n) (A : GapData κ c)
    (w : Fin A.nlev → Fin A.cells.length → ℝ) (hw0 : ∀ j e, 0 ≤ w j e)
    (hwΔ : ∀ j e, w j e ≤ dξ A.ξ j) :
    ∑ j, ∑ e, ENNReal.ofReal (w j e) * Pn (A.cells.get e).C n ≤
      perPoint n (fun x => (1 / 2) * gapSum κ c (Dn x)) +
        ∑ j, ∑ e, ENNReal.ofReal (w j e / 2) * Qn κ c (A.ξ j) (A.cells.get e).C n := by
  classical
  have hdisj : ∀ e e' : Fin A.cells.length, e ≠ e' →
      Disjoint (A.cells.get e).C.box (A.cells.get e').C.box := by
    intro e e' hne
    have hp := List.pairwise_iff_getElem.mp A.disj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · simpa using hp e.1 e'.1 e.isLt e'.isLt h
    · simpa using (hp e'.1 e.1 e'.isLt e.isLt h).symm
  have hdiv : ∀ a b : ℝ≥0∞, a / b = a * b⁻¹ := fun a b => div_eq_mul_inv a b
  have hassoc : ∀ a b d : ℝ≥0∞, a * (b * d) = a * b * d := fun a b d => (mul_assoc a b d).symm
  simp only [Pn, Qn, perPoint, hdiv, hassoc, ← Finset.sum_mul, ← add_mul]
  refine mul_le_mul' ?_ le_rfl
  -- both sides as one lower integral
  have hL : ∑ j, ∑ e, ENNReal.ofReal (w j e) *
      ∫⁻ x, ∑ t : Tuple 0 n, Gf (A.cells.get e).C n x t ∂torPi n =
      ∫⁻ x, ∑ j, ∑ e, ENNReal.ofReal (w j e) *
        ∑ t : Tuple 0 n, Gf (A.cells.get e).C n x t ∂torPi n := by
    rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun e _ =>
      (measurable_sum_Gf _ n).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_finsetSum _ fun e _ => (measurable_sum_Gf _ n).const_mul _]
    exact Finset.sum_congr rfl fun e _ => (lintegral_const_mul _ (measurable_sum_Gf _ n)).symm
  have hR : ∫⁻ x, ENNReal.ofReal ((1 / 2) * gapSum κ c (Dn x)) ∂torPi n +
      ∑ j, ∑ e, ENNReal.ofReal (w j e / 2) *
        ∫⁻ x, ∑ t : Tuple 1 n, Ff κ c (A.ξ j) (A.cells.get e).C n x t ∂torPi n =
      ∫⁻ x, ENNReal.ofReal ((1 / 2) * gapSum κ c (Dn x)) + ∑ j, ∑ e,
        ENNReal.ofReal (w j e / 2) *
          ∑ t : Tuple 1 n, Ff κ c (A.ξ j) (A.cells.get e).C n x t ∂torPi n := by
    have hmA : Measurable fun x : Fin n → Tor => ENNReal.ofReal ((1 / 2) * gapSum κ c (Dn x)) :=
      ENNReal.measurable_ofReal.comp ((measurable_gapSum_Dn κ c).const_mul _)
    rw [lintegral_add_left hmA]
    congr 1
    rw [lintegral_finsetSum _ fun j _ => Finset.measurable_sum _ fun e _ =>
      (measurable_sum_Ff _ _ _ _ n).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [lintegral_finsetSum _ fun e _ => (measurable_sum_Ff _ _ _ _ n).const_mul _]
    exact Finset.sum_congr rfl fun e _ =>
      (lintegral_const_mul _ (measurable_sum_Ff _ _ _ _ n)).symm
  rw [hL, hR]
  refine lintegral_mono fun x => ?_
  simp only [sum_Gf, sum_Ff]
  refine ennreal_ineq w hw0 (fun e v => if trip (Dn x) v ∈ (A.cells.get e).C.box then 1 else 0)
    (fun e v => by split_ifs <;> norm_num)
    (fun j v => Ncount (Dn x) (pot κ c (Dn x)) (A.ξ j) v) (fun j v => Nat.cast_nonneg _) _ ?_
  have hsum := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) =>
    pathwise_point (by omega) (Dn x) (pot κ c (Dn x)) v A.ξ A.ξ_pos A.ξ_mono
      (fun e => (A.cells.get e).C.box) hdisj w hw0 hwΔ
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  exact hsum

/-! ### The lower limit of `P_n(C)` -/

theorem lintegral_indicator_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) {S : Set β} (hS : MeasurableSet S) :
    ∫⁻ z, S.indicator 1 (f z) ∂μ = μ (f ⁻¹' S) := by
  rw [← lintegral_indicator_one (hf hS)]
  classical
  exact lintegral_congr fun z => by simp [Set.indicator_apply]

/-- The lower limit of `P_n(C)` is at least the corner sum (8.12) of `G0` (Lemma 8.23 with
`τ = 0`). -/
theorem le_liminf_Pn (C : GapCell)
    (hC : 0 ≤ C.a ∧ C.a ≤ C.a' ∧ 0 ≤ C.b ∧ C.b ≤ C.b' ∧ 0 ≤ C.s ∧ C.s ≤ C.s') :
    ENNReal.ofReal (cornerSum C G0) ≤ liminf (Pn C) atTop := by
  have hφ : ∀ v : Fin 0 → Pt, ENNReal.ofReal (cornerSum C G0) ≤ liminf (fun m : ℕ =>
      ∫⁻ z, Gf C (0 + m + 1) (marked (0 + m + 1) v z) (stdTuple 0 m) ∂torPi m) atTop := by
    intro v
    have hlim := tendsto_torPi_cell_G0 C hC v
    have hE : Tendsto (fun m : ℕ => torPi m {z | (kth (Dn (marked (0 + m + 1) v z)) 1
          (stdTuple 0 m 0), kth (Dn (marked (0 + m + 1) v z)) 2 (stdTuple 0 m 0),
          third (Dn (marked (0 + m + 1) v z)) (stdTuple 0 m 0)) ∈ C.box}) atTop
        (𝓝 (ENNReal.ofReal (cornerSum C G0))) :=
      (ENNReal.tendsto_ofReal hlim).congr fun m => ENNReal.ofReal_toReal (measure_ne_top _ _)
    have hE' : Tendsto (fun m : ℕ =>
        ∫⁻ z, Gf C (0 + m + 1) (marked (0 + m + 1) v z) (stdTuple 0 m) ∂torPi m) atTop
        (𝓝 (ENNReal.ofReal (cornerSum C G0))) :=
      hE.congr fun m => (lintegral_indicator_comp (torPi m)
        (WP_P6.measurable_marked (0 + m + 1) v) (measurableSet_cell C (stdTuple 0 m 0))).symm
    exact hE'.liminf_eq.ge
  have h := le_liminf_tuples 0 (Gf C) (Gf_perm C) (Gf_trans C) (Gf_meas C)
    (fun _ => ENNReal.ofReal (cornerSum C G0)) hφ
  rw [WP_P3.lintegral_fin_zero] at h
  exact h

end WP_T6

end

end TSPConstant
