/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur
import TSPConstant.Upper.Spur.Pieces.Multi
import TSPConstant.Upper.Spur.Pieces.Window
import TSPConstant.Upper.Spur.Pieces.Moments
import TSPConstant.Upper.Coupling.Serpentine

/-!
# One strip with a random number of arrivals (Steps 5 and 6 of Proposition 9.16)

Owned by WP-U6d (item 4 of WP-U6a's remaining work; `lean_work/wp/WP-U6s.md`, Section 5,
Steps 4 and 5). The strips are WP-U6a's infinite renewal strips (`iStrip`); in the window
`(0, T]` a strip has a Poisson number `N` of arrivals with mean `h T`.

* `nArr T p`: the number of arrivals of `p` in `(0, T]`; `nArr_eq`, `measurable_nArr`.
* `lintegral_nArr`: the law of `nArr` is Poisson with mean `h T`; its mean
  (`lintegral_nArr_cast`), its upper tail by the fourth central moment (`lintegral_nArr_sub_le`)
  and its lower tail by Chebyshev's inequality (`lintegral_nArr_lt_le`).
* `lintegral_back_le`: the mean distance from the right end `T` of the window to the first of the
  last `w` arrivals (Step 5 of the proof of Proposition 9.16, used for the completion edges and
  for the jumps between strips), bounded through a deterministic vertex `m` and WP-U4's
  `integral_endDev_le`.
* `nbhd`, `measurePreserving_nbhd`: a strip and its two neighbours among `M` independent strips
  have the law `triStrip` of WP-U6s's interface.
* `lintegral_sum_len_le`: Step 6 of the proof of Proposition 9.16, the expected cost of the rule
  with spurs up to the random number of arrivals, from `StripSpurBound.lintegral_len_le` for a
  deterministic horizon `M'` and the tail of `N` beyond `M'`.

All declarations are in the namespace `TSPConstant.WP_U6d`.
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6d

noncomputable section

open BHHBounds (Pt euclidDist)
open BHHBounds.Upper (poissonProb poissonProb_nonneg)
open WP_U6a (iStrip iPoint iWinEvent iMulti)
open WP_U6s (StripSample Tri triStrip StripGood TriGood StripSpurBound)

/-! ## Vertices of a strip -/

theorem iPoint_fst (p : StripSample) (j : ℕ) : (iPoint p j).1 = ∑ l ∈ range j, p.1 l := rfl

theorem iPoint_snd (p : StripSample) (j : ℕ) : (iPoint p j).2 = p.2 j := rfl

theorem iPoint_fst_mono {p : StripSample} (hp : ∀ l, 0 ≤ p.1 l) {a b : ℕ} (hab : a ≤ b) :
    (iPoint p a).1 ≤ (iPoint p b).1 := by
  rw [iPoint_fst, iPoint_fst]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hab) fun l _ _ => hp l

theorem iPoint_fst_strictMono {p : StripSample} (hp : ∀ l, 0 < p.1 l) {a b : ℕ} (hab : a < b) :
    (iPoint p a).1 < (iPoint p b).1 := by
  rw [iPoint_fst, iPoint_fst]
  exact Finset.sum_lt_sum_of_subset (Finset.range_mono hab.le) (Finset.mem_range.mpr hab)
    Finset.notMem_range_self (hp a) (fun l _ _ => (hp l).le)

theorem iPoint_fst_nonneg {p : StripSample} (hp : ∀ l, 0 ≤ p.1 l) (j : ℕ) :
    0 ≤ (iPoint p j).1 := by
  rw [iPoint_fst]
  exact Finset.sum_nonneg fun l _ => hp l

/-- In the window `(0, T]` with `k` arrivals, the vertices `0, ..., k` lie left of `T`. -/
theorem iPoint_fst_le_of_win {T : ℝ} {k : ℕ} {p : StripSample} (hp : p ∈ iWinEvent T k) {j : ℕ}
    (hj : j ≤ k) : (iPoint p j).1 ≤ T := by
  refine le_trans ?_ hp.2.1
  rw [iPoint_fst, iPoint_fst]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) fun l hl _ =>
    (hp.1 l (by have := Finset.mem_range.mp hl; omega)).le

/-- In the window `(0, T]` with `k` arrivals, the vertices after `k` lie right of `T`. -/
theorem lt_iPoint_fst_of_win {T : ℝ} {k : ℕ} {p : StripSample} (hp : p ∈ iWinEvent T k)
    (hg : ∀ l, 0 ≤ p.1 l) {j : ℕ} (hj : k < j) : T < (iPoint p j).1 :=
  lt_of_lt_of_le hp.2.2 (iPoint_fst_mono hg (by omega))

/-! ## The number of arrivals in a window -/

theorem exists_nArr (T : ℝ) (p : StripSample) :
    ∃ k, T < (iPoint p (k + 1)).1 ∨ ∀ j, (iPoint p (j + 1)).1 ≤ T := by
  by_cases h : ∃ k, T < (iPoint p (k + 1)).1
  · obtain ⟨k, hk⟩ := h
    exact ⟨k, Or.inl hk⟩
  · exact ⟨0, Or.inr fun j => not_lt.mp fun hj => h ⟨j, hj⟩⟩

/-- The number of arrivals of a strip sample in the window `(0, T]`: the least `k` with
`T < X_{k+1}` (and `0` if there is none). On the event `iWinEvent T k` it is `k` (`nArr_eq`). -/
def nArr (T : ℝ) (p : StripSample) : ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_nArr T p)

theorem nArr_eq_iff (T : ℝ) (p : StripSample) (k : ℕ) :
    nArr T p = k ↔ (T < (iPoint p (k + 1)).1 ∨ ∀ j, (iPoint p (j + 1)).1 ≤ T) ∧
      ∀ m < k, ¬(T < (iPoint p (m + 1)).1 ∨ ∀ j, (iPoint p (j + 1)).1 ≤ T) := by
  unfold nArr
  exact @Nat.find_eq_iff k _ (Classical.decPred _) (exists_nArr T p)

theorem nArr_eq {T : ℝ} {k : ℕ} {p : StripSample} (hp : p ∈ iWinEvent T k) : nArr T p = k := by
  rw [nArr_eq_iff]
  refine ⟨Or.inl hp.2.2, fun m hm h => ?_⟩
  rcases h with h | h
  · exact absurd (iPoint_fst_le_of_win hp (show m + 1 ≤ k by omega)) (not_le.mpr h)
  · exact absurd (h k) (not_le.mpr hp.2.2)

theorem measurable_nArr (T : ℝ) : Measurable (nArr T) := by
  have hc : ∀ j, Measurable fun p : StripSample => (iPoint p j).1 :=
    fun j => (WP_U6a.continuous_iPoint j).fst.measurable
  have hm : ∀ k, MeasurableSet {p : StripSample |
      T < (iPoint p (k + 1)).1 ∨ ∀ j, (iPoint p (j + 1)).1 ≤ T} := by
    intro k
    rw [Set.ofPred_or, Set.ofPred_forall]
    exact (measurableSet_lt measurable_const (hc (k + 1))).union
      (MeasurableSet.iInter fun j => measurableSet_le (hc (j + 1)) measurable_const)
  exact @measurable_find StripSample _
    (fun p k => T < (iPoint p (k + 1)).1 ∨ ∀ j, (iPoint p (j + 1)).1 ≤ T)
    (fun _ => Classical.decPred _) (exists_nArr T) hm

/-- Almost every strip sample lies in the window event of its own number of arrivals. -/
theorem ae_mem_win (G : StripGrid) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ p ∂(iStrip G), p ∈ iWinEvent T (nArr T p) := by
  filter_upwards [WP_U6a.ae_mem_iUnion_iWinEvent G hT] with p hp
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
  rw [nArr_eq hk]
  exact hk

/-- The law of the number of arrivals is Poisson with mean `h T`. -/
theorem lintegral_nArr (G : StripGrid) {T : ℝ} (hT : 0 < T) (f : ℕ → ℝ≥0∞) :
    ∫⁻ p, f (nArr T p) ∂(iStrip G) =
      ∑' k, ENNReal.ofReal (poissonProb (G.h * T) k) * f k := by
  rw [WP_U6a.lintegral_iStrip_eq_tsum_win G hT]
  refine tsum_congr fun k => ?_
  rw [setLIntegral_congr_fun (g := fun _ => f k) (WP_U6a.measurableSet_iWinEvent T k)
    (fun p hp => by rw [nArr_eq hp]), setLIntegral_const, WP_U6a.iStrip_iWinEvent G hT k,
    mul_comm]

/-- The mean number of arrivals in `(0, T]` is `h T`. -/
theorem lintegral_nArr_cast (G : StripGrid) {T : ℝ} (hT : 0 < T) :
    ∫⁻ p, ENNReal.ofReal (nArr T p : ℝ) ∂(iStrip G) = ENNReal.ofReal (G.h * T) := by
  have hμ : 0 ≤ G.h * T := (mul_pos G.h_pos hT).le
  rw [lintegral_nArr G hT (fun k => ENNReal.ofReal (k : ℝ))]
  have h := BHHBounds.Upper.hasSum_mul_poissonProb (G.h * T)
  conv_rhs => rw [← h.tsum_eq]
  rw [ENNReal.ofReal_tsum_of_nonneg
    (fun k => mul_nonneg (Nat.cast_nonneg k) (poissonProb_nonneg hμ k)) h.summable]
  refine tsum_congr fun k => ?_
  rw [← ENNReal.ofReal_mul (poissonProb_nonneg hμ k), mul_comm]

/-- The upper tail of the number of arrivals beyond a horizon `M' ≥ h T + d` (fourth central
moment, Step 6 of the proof of Proposition 9.16). -/
theorem lintegral_nArr_sub_le (G : StripGrid) {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : 0 < d)
    {M' : ℕ} (hM' : G.h * T + d ≤ M') :
    ∫⁻ p, ENNReal.ofReal ((nArr T p - M' : ℕ) : ℝ) ∂(iStrip G) ≤
      ENNReal.ofReal ((3 * (G.h * T) ^ 2 + G.h * T) * (G.h * T / d ^ 4 + 1 / d ^ 3)) := by
  have hμ : 0 ≤ G.h * T := (mul_pos G.h_pos hT).le
  rw [lintegral_nArr G hT (fun k => ENNReal.ofReal ((k - M' : ℕ) : ℝ))]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  simp_rw [← ENNReal.ofReal_mul (poissonProb_nonneg hμ _)]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ =>
    mul_nonneg (poissonProb_nonneg hμ k) (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ k ∈ range n, poissonProb (G.h * T) k * ((k - M' : ℕ) : ℝ) ≤
      ∑ k ∈ (range n).filter (fun k => M' ≤ k), (k : ℝ) * poissonProb (G.h * T) k := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun k _ => ?_
    split_ifs with hk
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k M')
        (poissonProb_nonneg hμ k)
    · rw [Nat.sub_eq_zero_of_le (by omega), Nat.cast_zero, mul_zero]
  refine h1.trans (WP_U6a.sum_mul_poissonProb_le_of_ge hμ hd _ fun k hk => ?_)
  have hk : M' ≤ k := (Finset.mem_filter.mp hk).2
  have : (M' : ℝ) ≤ k := by exact_mod_cast hk
  linarith

/-- The lower tail of the number of arrivals below `n₀ ≤ h T - d` (Chebyshev). -/
theorem lintegral_nArr_lt_le (G : StripGrid) {T : ℝ} (hT : 0 < T) {d : ℝ} (hd : 0 < d)
    {n₀ : ℕ} (hn₀ : (n₀ : ℝ) ≤ G.h * T - d) :
    ∫⁻ p, (if nArr T p < n₀ then (1 : ℝ≥0∞) else 0) ∂(iStrip G) ≤
      ENNReal.ofReal (G.h * T / d ^ 2) := by
  have hμ : 0 ≤ G.h * T := (mul_pos G.h_pos hT).le
  rw [lintegral_nArr G hT (fun k => if k < n₀ then (1 : ℝ≥0∞) else 0)]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  have hterm : ∀ k, ENNReal.ofReal (poissonProb (G.h * T) k) *
      (if k < n₀ then (1 : ℝ≥0∞) else 0) =
      ENNReal.ofReal (if k < n₀ then poissonProb (G.h * T) k else 0) := by
    intro k
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ => by
    split_ifs
    · exact poissonProb_nonneg hμ k
    · exact le_rfl]
  refine ENNReal.ofReal_le_ofReal ?_
  have hd2 : 0 < d ^ 2 := by positivity
  have hsq := BHHBounds.Upper.hasSum_sq_sub_poissonProb (G.h * T)
  have h1 : ∀ k, (if k < n₀ then poissonProb (G.h * T) k else 0) ≤
      ((k : ℝ) - G.h * T) ^ 2 * poissonProb (G.h * T) k / d ^ 2 := by
    intro k
    have hp := poissonProb_nonneg hμ k
    split_ifs with hk
    · rw [le_div_iff₀ hd2]
      have hk' : (k : ℝ) + 1 ≤ n₀ := by exact_mod_cast hk
      have hdk : d ≤ G.h * T - k := by linarith
      have hsq' : d ^ 2 ≤ ((k : ℝ) - G.h * T) ^ 2 := by nlinarith
      nlinarith
    · positivity
  calc ∑ k ∈ range n, (if k < n₀ then poissonProb (G.h * T) k else 0)
      ≤ ∑ k ∈ range n, ((k : ℝ) - G.h * T) ^ 2 * poissonProb (G.h * T) k / d ^ 2 :=
        Finset.sum_le_sum fun k _ => h1 k
    _ = (∑ k ∈ range n, ((k : ℝ) - G.h * T) ^ 2 * poissonProb (G.h * T) k) / d ^ 2 := by
        rw [Finset.sum_div]
    _ ≤ G.h * T / d ^ 2 := by
        refine div_le_div_of_nonneg_right ?_ hd2.le
        exact sum_le_hasSum _ (fun k _ => mul_nonneg (sq_nonneg _) (poissonProb_nonneg hμ k))
          hsq

/-! ## The right end of a strip (Step 5) -/

/-- Pointwise bound of the distance from `T` to the first of the last `w` arrivals: by the
deviation of a deterministic vertex `m` from `T`, or by `T` when there are fewer than
`m + w - 1` arrivals. -/
theorem back_le {T : ℝ} {p : StripSample} (hp : ∀ l, 0 < p.1 l) (w m : ℕ) :
    ENNReal.ofReal (T - (iPoint p (nArr T p + 1 - w)).1) ≤
      ENNReal.ofReal |(iPoint p m).1 - T| +
        ENNReal.ofReal T * (if nArr T p < m + w - 1 then (1 : ℝ≥0∞) else 0) := by
  have hg : ∀ l, 0 ≤ p.1 l := fun l => (hp l).le
  split_ifs with hN
  · rw [mul_one]
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) le_add_self
    linarith [iPoint_fst_nonneg hg (nArr T p + 1 - w)]
  · rw [mul_zero, add_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := iPoint_fst_mono hg (show m ≤ nArr T p + 1 - w by omega)
    have h2 := le_abs_self (T - (iPoint p m).1)
    rw [abs_sub_comm] at h2
    linarith

/-- The deviation of the vertex `m` from the right end of the window `T = M h`, in WP-U4's form
(`endDev` with `w = 1`). -/
theorem lintegral_abs_sub_le (G : StripGrid) {M : ℕ} (hM : 0 < M) (m : ℕ) :
    ∫⁻ p, ENNReal.ofReal |(iPoint p m).1 - M * G.h| ∂(iStrip G) ≤
      ENNReal.ofReal (M * G.h * Real.sqrt (((m : ℝ) / (M * G.h ^ 2) - 1) ^ 2 +
        (m : ℝ) / (M * G.h ^ 2) ^ 2)) := by
  have hT : (0 : ℝ) < M * G.h := mul_pos (by exact_mod_cast hM) G.h_pos
  obtain ⟨hint, hle⟩ := WP_U4.integral_endDev_le G hM (w := 1) (K := m) le_rfl (by omega)
  have hpt : ∀ p : StripSample, |(iPoint p m).1 - M * G.h| =
      M * G.h * WP_U4.endDev G M 1 (WP_U6a.truncStrip m p) := by
    intro p
    unfold WP_U4.endDev
    rw [Nat.add_sub_cancel, sub_self, zero_div, add_zero,
      WP_U6a.stripPoint_truncStrip m p le_rfl]
    have : (iPoint p m).1 / (M * G.h) - 1 = ((iPoint p m).1 - M * G.h) / (M * G.h) := by
      rw [eq_div_iff hT.ne', sub_mul, div_mul_cancel₀ _ hT.ne', one_mul]
    rw [this, abs_div, abs_of_pos hT, mul_div_cancel₀ _ hT.ne']
  have hnn : ∀ q : (Fin m → ℝ) × (Fin (m + 1) → ℝ), 0 ≤ WP_U4.endDev G M 1 q := by
    intro q
    unfold WP_U4.endDev
    rw [Nat.add_sub_cancel, sub_self, zero_div, add_zero]
    exact abs_nonneg _
  simp_rw [hpt, ENNReal.ofReal_mul hT.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine mul_le_mul_right ?_ _
  have hmp := WP_U6a.measurePreserving_truncStrip G m
  refine (le_of_eq (hmp.lintegral_comp (f := fun q => ENNReal.ofReal (WP_U4.endDev G M 1 q))
    (ENNReal.measurable_ofReal.comp (WP_U4.measurable_endDev G M 1 m)))).trans ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)]
  exact ENNReal.ofReal_le_ofReal (hle.trans (by norm_num))

/-- **Step 5 of the proof of Proposition 9.16**: the mean distance from the right end `T = M h`
of the window to the first of the last `w` arrivals (to the vertex `0` if there are fewer than
`w`), for any vertex `m` with `m + w - 1 ≤ h T - d`. -/
theorem lintegral_back_le (G : StripGrid) {M : ℕ} (hM : 0 < M) (w m : ℕ) {d : ℝ} (hd : 0 < d)
    (hm : ((m + w - 1 : ℕ) : ℝ) ≤ G.h * (M * G.h) - d) :
    ∫⁻ p, ENNReal.ofReal (M * G.h - (iPoint p (nArr (M * G.h) p + 1 - w)).1) ∂(iStrip G) ≤
      ENNReal.ofReal (M * G.h * (Real.sqrt (((m : ℝ) / (M * G.h ^ 2) - 1) ^ 2 +
        (m : ℝ) / (M * G.h ^ 2) ^ 2) + G.h * (M * G.h) / d ^ 2)) := by
  have hT : (0 : ℝ) < M * G.h := mul_pos (by exact_mod_cast hM) G.h_pos
  have hae : ∀ᵐ p ∂(iStrip G), ENNReal.ofReal (M * G.h - (iPoint p (nArr (M * G.h) p + 1 - w)).1)
      ≤ ENNReal.ofReal |(iPoint p m).1 - M * G.h| + ENNReal.ofReal (M * G.h) *
        (if nArr (M * G.h) p < m + w - 1 then (1 : ℝ≥0∞) else 0) := by
    filter_upwards [WP_U6s.ae_stripGood G] with p hp
    exact back_le hp.1 w m
  refine (lintegral_mono_ae hae).trans ?_
  have hmeas : Measurable fun p : StripSample => ENNReal.ofReal |(iPoint p m).1 - M * G.h| :=
    ENNReal.measurable_ofReal.comp
      (((WP_U6a.continuous_iPoint m).fst.sub continuous_const).abs.measurable)
  rw [lintegral_add_left hmeas, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have h1 := lintegral_abs_sub_le G hM m
  have h2 := lintegral_nArr_lt_le G hT hd (n₀ := m + w - 1) hm
  have hs : 0 ≤ Real.sqrt (((m : ℝ) / (M * G.h ^ 2) - 1) ^ 2 + (m : ℝ) / (M * G.h ^ 2) ^ 2) :=
    Real.sqrt_nonneg _
  have hq : 0 ≤ G.h * (M * G.h) / d ^ 2 := by
    have := G.h_pos
    positivity
  rw [mul_add, ENNReal.ofReal_add (mul_nonneg hT.le hs) (mul_nonneg hT.le hq),
    ENNReal.ofReal_mul hT.le (q := G.h * (M * G.h) / d ^ 2)]
  exact add_le_add h1 (mul_le_mul_right h2 _)

/-! ## A strip and its neighbours -/

/-- The strip `s` of `M` strips and its two neighbours (`s - 1` below, `s + 1` above); at the
boundary the indices are clamped, where the triple is not used. -/
def nbhd {M : ℕ} (s : Fin M) (ω : Fin M → StripSample) : Tri :=
  (ω s, ω ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩,
    ω ⟨min (s.val + 1) (M - 1), by have := s.isLt; omega⟩)

theorem measurable_nbhd {M : ℕ} (s : Fin M) : Measurable (nbhd s) :=
  (measurable_pi_apply _).prodMk ((measurable_pi_apply _).prodMk (measurable_pi_apply _))

/-- An interior strip and its two neighbours among `M` independent strips are three
independent strips (the restriction theorem used at the start of Section 9.6). -/
theorem measurePreserving_nbhd (G : StripGrid) {M : ℕ} (s : Fin M) (hs1 : 1 ≤ s.val)
    (hs2 : s.val + 1 < M) : MeasurePreserving (nbhd s) (iMulti G M) (triStrip G) := by
  set b : Fin M := ⟨s.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ with hb
  set c : Fin M := ⟨min (s.val + 1) (M - 1), by have := s.isLt; omega⟩ with hc
  have hab : s ≠ b := by
    intro h
    have := congrArg Fin.val h
    simp only [hb] at this
    omega
  have hac : s ≠ c := by
    intro h
    have := congrArg Fin.val h
    simp only [hc] at this
    omega
  have hbc : b ≠ c := by
    intro h
    have := congrArg Fin.val h
    simp only [hb, hc] at this
    omega
  have hind : iIndepFun (fun i (ω : Fin M → StripSample) => ω i) (iMulti G M) :=
    iIndepFun_pi (μ := fun _ : Fin M => iStrip G) (X := fun _ => id) (fun _ => aemeasurable_id)
  have hev : ∀ i, MeasurePreserving (fun ω : Fin M → StripSample => ω i) (iMulti G M)
      (iStrip G) := fun i => measurePreserving_eval (fun _ : Fin M => iStrip G) i
  refine ⟨measurable_nbhd s, ?_⟩
  have h1 : IndepFun (fun ω : Fin M → StripSample => ω b) (fun ω => ω c) (iMulti G M) :=
    hind.indepFun hbc
  have h2 : IndepFun (fun ω : Fin M → StripSample => ω s) (fun ω => (ω b, ω c)) (iMulti G M) :=
    (hind.indepFun_prodMk (fun i => measurable_pi_apply i) b c s hab.symm hac.symm).symm
  have e1 := (indepFun_iff_map_prod_eq_prod_map_map (hev b).measurable.aemeasurable
    (hev c).measurable.aemeasurable).mp h1
  have e2 := (indepFun_iff_map_prod_eq_prod_map_map (hev s).measurable.aemeasurable
    ((hev b).measurable.prodMk (hev c).measurable).aemeasurable).mp h2
  rw [(hev b).map_eq, (hev c).map_eq] at e1
  rw [(hev s).map_eq, e1] at e2
  exact e2

/-! ## The cost of a strip with spurs up to its random number of arrivals (Step 6) -/

/-- Almost every sample of three strips is good, and its middle strip lies in the window event of
its number of arrivals. -/
theorem ae_tri_win (G : StripGrid) {T : ℝ} (hT : 0 < T) :
    ∀ᵐ ω ∂(triStrip G), TriGood G ω ∧ ω.1 ∈ iWinEvent T (nArr T ω.1) := by
  have hfst : MeasurePreserving (fun ω : Tri => ω.1) (triStrip G) (iStrip G) :=
    measurePreserving_fst
  filter_upwards [WP_U6s.ae_triGood G, hfst.quasiMeasurePreserving.ae (ae_mem_win G hT)] with
    ω h1 h2
  exact ⟨h1, h2⟩

/-- Pointwise form of Step 6: the cost of the steps beyond the horizon `M'` is at most
`L (T + h)` per step. -/
theorem sum_len_le_split (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) {T : ℝ} {ω : Tri}
    (hω : TriGood Q.G ω) (hwin : ω.1 ∈ iWinEvent T (nArr T ω.1)) (M' : ℕ) :
    ∑ n ∈ range (nArr T ω.1 + 1 - Q.w), B.len ω n ≤
      ∑ n ∈ range M', B.len ω n + B.L * (T + Q.G.h) * ((nArr T ω.1 - M' : ℕ) : ℝ) := by
  have hL := B.L_nonneg
  have hh := Q.G.h_pos
  have hw := Q.w_pos
  set N := nArr T ω.1 with hNdef
  have hg : ∀ l, 0 ≤ ω.1.1 l := fun l => (hω.1.1 l).le
  have hT0 : 0 ≤ T := le_trans (iPoint_fst_nonneg hg N) (iPoint_fst_le_of_win hwin le_rfl)
  rcases le_total (N + 1 - Q.w) M' with h | h
  · have h1 : ∑ n ∈ range (N + 1 - Q.w), B.len ω n ≤ ∑ n ∈ range M', B.len ω n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun n _ _ => B.len_nonneg ω n
    have h2 : 0 ≤ B.L * (T + Q.G.h) * ((N - M' : ℕ) : ℝ) := by positivity
    linarith
  · rw [← Finset.sum_range_add_sum_Ico _ h]
    have hIco : ∑ n ∈ Finset.Ico M' (N + 1 - Q.w), B.len ω n ≤
        ∑ _n ∈ Finset.Ico M' (N + 1 - Q.w), B.L * (T + Q.G.h) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' := (Finset.mem_Ico.mp hn).2
      refine (B.len_le ω hω n).trans ?_
      have hX := iPoint_fst_le_of_win hwin (show Q.w + n ≤ N by omega)
      exact mul_le_mul_of_nonneg_left (by linarith) hL
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hIco
    have hcount : ((N + 1 - Q.w - M' : ℕ) : ℝ) ≤ ((N - M' : ℕ) : ℝ) := by
      exact_mod_cast (show N + 1 - Q.w - M' ≤ N - M' by omega)
    have hpos : 0 ≤ B.L * (T + Q.G.h) := by positivity
    nlinarith

/-- **Step 6 of the proof of Proposition 9.16**: the expected cost of the rule with spurs up to
the random number `N` of arrivals in `(0, T]` is at most `M' g + C` for the first `M'` steps plus
`L (T + h)` times the tail `E (N - M')⁺`, for any horizon `M' ≥ h T + d`. -/
theorem lintegral_sum_len_le (Q : SpurProblem) {g : ℝ} (B : StripSpurBound Q g) {T : ℝ}
    (hT : 0 < T) {d : ℝ} (hd : 0 < d) {M' : ℕ} (hM' : Q.G.h * T + d ≤ M') :
    ∫⁻ ω, ENNReal.ofReal (∑ n ∈ range (nArr T ω.1 + 1 - Q.w), B.len ω n) ∂(triStrip Q.G) ≤
      ENNReal.ofReal (M' * g + B.C) + ENNReal.ofReal (B.L * (T + Q.G.h)) *
        ENNReal.ofReal ((3 * (Q.G.h * T) ^ 2 + Q.G.h * T) * (Q.G.h * T / d ^ 4 + 1 / d ^ 3)) := by
  have hL := B.L_nonneg
  have hh := Q.G.h_pos
  have hLT : 0 ≤ B.L * (T + Q.G.h) := by positivity
  have hae : ∀ᵐ ω ∂(triStrip Q.G),
      ENNReal.ofReal (∑ n ∈ range (nArr T ω.1 + 1 - Q.w), B.len ω n) ≤
        ENNReal.ofReal (∑ n ∈ range M', B.len ω n) + ENNReal.ofReal (B.L * (T + Q.G.h)) *
          ENNReal.ofReal ((nArr T ω.1 - M' : ℕ) : ℝ) := by
    filter_upwards [ae_tri_win Q.G hT] with ω hω
    rw [← ENNReal.ofReal_mul hLT]
    exact (ENNReal.ofReal_le_ofReal (sum_len_le_split Q B hω.1 hω.2 M')).trans
      ENNReal.ofReal_add_le
  refine (lintegral_mono_ae hae).trans ?_
  have hm1 : Measurable fun ω : Tri => ENNReal.ofReal (∑ n ∈ range M', B.len ω n) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun n _ => B.measurable_len n)
  rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine add_le_add (B.lintegral_len_le M') (mul_le_mul_right ?_ _)
  have hfst : MeasurePreserving (fun ω : Tri => ω.1) (triStrip Q.G) (iStrip Q.G) :=
    measurePreserving_fst
  have hm2 : Measurable fun p : StripSample => ENNReal.ofReal ((nArr T p - M' : ℕ) : ℝ) :=
    (measurable_from_nat (f := fun k : ℕ => ENNReal.ofReal ((k - M' : ℕ) : ℝ))).comp
      (measurable_nArr T)
  exact (le_of_eq (hfst.lintegral_comp hm2)).trans (lintegral_nArr_sub_le Q.G hT hd hM')

end

end TSPConstant.WP_U6d
