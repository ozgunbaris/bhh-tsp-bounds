/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 10: the law of the histories on the infinite
strip (the end of item B2 of RECORD.md Section 5.2).

* `lintegral_oneRev`: the one-revelation identity on `iStrip` (Lemma Y1.8): for `F` that reads the
  first `N + 1` decision configurations, the mean of `F` equals the mean of
  `∑ κ π(κ | c_N) F(…, κ_N := κ)`. Proof: truncation to `K = w + N + Ly + Lg + 1` gaps, the mixture
  over cell words after `N` steps, constancy of the history on a box, and the box law.
* `lintegral_hist`: by induction on `N`, the mean over the strip of a function of the initial
  configuration and the first `N` decision configurations is `chainE p0Y N F`, with `p0Y` the law
  of the initial configuration.
-/
import TSPConstant3.Upper.Y1.BoxLaw

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open WP_U6a (iStrip)
open WP_U6c (Samp ofTrunc)

noncomputable section

namespace Y1

/-- The mean of a function of a variable with finitely many values. -/
theorem lintegral_comp_fintype {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [Fintype β]
    [MeasurableSingletonClass β] (μ : Measure Ω) {Y : Ω → β} (hY : Measurable Y)
    (h : β → ℝ≥0∞) : ∫⁻ ω, h (Y ω) ∂μ = ∑ b, μ (Y ⁻¹' {b}) * h b := by
  rw [← lintegral_map (measurable_of_countable h) hY, lintegral_fintype]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Measure.map_apply hY (measurableSet_singleton b), mul_comm]

variable (Q : RevProblem)

/-- The law of the initial configuration. -/
def p0Y (c : Q.R.Config) : ℝ := (iStrip Q.toP1.G).real {q | c0Of Q q = c}

theorem p0Y_nonneg (c : Q.R.Config) : 0 ≤ p0Y Q c := measureReal_nonneg

/-- The decision configurations up to the arrival `w + N` read only the first `K` gaps and `K + 1`
heights. -/
theorem Ycfg_trunc {N K : ℕ} (hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K) (q : Samp) {v : ℕ}
    (hv : v ≤ Q.R.w + N) : Ycfg Q (ofTrunc (WP_U6a.truncStrip K q)) v = Ycfg Q q v := by
  unfold Ycfg ofTrunc WP_U6a.truncStrip
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · change hCell _ (WP_U3.extR (fun i : Fin (K + 1) => q.2 i.val) _) = _
    rw [WP_U3.extR_of_lt _ (by omega)]
  · change gCell _ (WP_U3.extR (fun i : Fin K => q.1 i.val) _) = _
    rw [WP_U3.extR_of_lt _ (by omega)]

/-- A point of a box of cells. -/
theorem exists_inBox {K s : ℕ} (gc : (l : Fin K) → Fin (GgS Q s l).Ng)
    (hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny) : ∃ p, InBox Q s gc hc p :=
  ⟨(fun l => (gapSet_nonempty _ (gc l)).some, fun k => (heightSet_nonempty _ (hc k)).some),
    fun l => (gapSet_nonempty _ (gc l)).some_mem, fun k => (heightSet_nonempty _ (hc k)).some_mem⟩

/-- The data of a history: the initial configuration and the first `N + 1` decision
configurations. -/
def histD (N : ℕ) (q : Samp) : Q.R.Config × (Fin (N + 1) → Q.R.DConf) :=
  (c0Of Q q, fun k => κsOf Q q k.val)

theorem measurable_histD (N : ℕ) : Measurable (histD Q N) :=
  (measurable_c0Of Q).prodMk (measurable_pi_iff.mpr fun k => measurable_κsOf Q k.val)

theorem extD_histD (N : ℕ) (q : Samp) : ∀ k ≤ N, κsOf Q q k = extD Q (histD Q N q).2 k := by
  intro k hk
  unfold extD histD
  rw [dif_pos (by omega)]

/-- **The one-revelation identity** on the infinite strip (Lemma Y1.8). -/
theorem lintegral_oneRev (N : ℕ) (F : Q.R.Config → (ℕ → Q.R.DConf) → ℝ)
    (hF0 : ∀ c κs, 0 ≤ F c κs) (hF : ∀ c κs κs', (∀ k ≤ N, κs k = κs' k) → F c κs = F c κs') :
    ∫⁻ q, ENNReal.ofReal (F (c0Of Q q) (κsOf Q q)) ∂(iStrip Q.toP1.G) =
      ∫⁻ q, ENNReal.ofReal (∑ κ : Q.R.DConf, Q.R.revW (cfgAt Q (c0Of Q q) (κsOf Q q) N) κ *
        F (c0Of Q q) (Function.update (κsOf Q q) N κ)) ∂(iStrip Q.toP1.G) := by
  have hw := Q.R.w_pos
  set K := Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 with hKdef
  have hK : Q.R.w + N + Q.R.Ly + Q.R.Lg + 1 ≤ K := le_rfl
  -- both sides as functions of the data `histD`
  set gL : Q.R.Config × (Fin (N + 1) → Q.R.DConf) → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (F d.1 (extD Q d.2)) with hgL
  set gR : Q.R.Config × (Fin (N + 1) → Q.R.DConf) → ℝ≥0∞ := fun d =>
    ENNReal.ofReal (∑ κ : Q.R.DConf, Q.R.revW (cfgAt Q d.1 (extD Q d.2) N) κ *
      F d.1 (Function.update (extD Q d.2) N κ)) with hgR
  have hL : ∀ q, ENNReal.ofReal (F (c0Of Q q) (κsOf Q q)) = gL (histD Q N q) := fun q => by
    rw [hgL]
    dsimp only
    rw [hF _ _ _ (extD_histD Q N q)]
    rfl
  have hR : ∀ q, ENNReal.ofReal (∑ κ : Q.R.DConf, Q.R.revW (cfgAt Q (c0Of Q q) (κsOf Q q) N) κ *
      F (c0Of Q q) (Function.update (κsOf Q q) N κ)) = gR (histD Q N q) := fun q => by
    rw [hgR]
    dsimp only
    have hc : cfgAt Q (c0Of Q q) (κsOf Q q) N = cfgAt Q (c0Of Q q) (extD Q (histD Q N q).2) N :=
      cfgAt_congr Q fun k hk => extD_histD Q N q k hk.le
    rw [hc]
    congr 2
    funext κ
    congr 1
    refine hF _ _ _ fun k hk => ?_
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne, extD_histD Q N q k hlt.le]
  simp_rw [hL, hR]
  -- truncation
  have htr : ∀ q, histD Q N q = histD Q N (ofTrunc (WP_U6a.truncStrip K q)) := fun q => by
    unfold histD c0Of κsOf
    rw [Ycfg_trunc Q hK q (by omega)]
    congr 1
    funext k
    rw [Ycfg_trunc Q hK q (by have := k.isLt; omega)]
  have hmp := WP_U6a.measurePreserving_truncStrip Q.toP1.G K
  have hm : ∀ g : Q.R.Config × (Fin (N + 1) → Q.R.DConf) → ℝ≥0∞,
      ∫⁻ q, g (histD Q N q) ∂(iStrip Q.toP1.G) =
        ∫⁻ p, g (histD Q N (ofTrunc p)) ∂(WP_U3.stripMeasure Q.toP1.G K) := by
    intro g
    rw [lintegral_congr fun q => congrArg g (htr q)]
    exact hmp.lintegral_comp ((measurable_of_countable g).comp
      ((measurable_histD Q N).comp (WP_U6c.measurable_ofTrunc K)))
  rw [hm gL, hm gR]
  -- the mixture over the cells after `N` steps
  rw [lintegral_stripMeasure_cells Q.toP1.G (fun l : Fin K => GgS Q N l)
      (fun k : Fin (K + 1) => GyS Q N k) (fun l => GgS_h Q N l) (fun k => GyS_h Q N k),
    lintegral_stripMeasure_cells Q.toP1.G (fun l : Fin K => GgS Q N l)
      (fun k : Fin (K + 1) => GyS Q N k) (fun l => GgS_h Q N l) (fun k => GyS_h Q N k)]
  refine Finset.sum_congr rfl fun gc _ => Finset.sum_congr rfl fun hc _ => ?_
  congr 1
  obtain ⟨p₀, hp₀⟩ := exists_inBox Q gc hc
  have hbox : ∀ᵐ p ∂(cellMeasure (fun l : Fin K => GgS Q N l) (fun k : Fin (K + 1) => GyS Q N k)
      gc hc), InBox Q N gc hc p := ae_cellMeasure_mem _ _ gc hc
  have hK' : Q.R.w + N + Q.R.Ly + Q.R.Lg ≤ K := by omega
  set c0 := c0Of Q (ofTrunc p₀)
  set ks := κsOf Q (ofTrunc p₀)
  -- the left side
  have hLae : ∀ᵐ p ∂(cellMeasure (fun l : Fin K => GgS Q N l) (fun k : Fin (K + 1) => GyS Q N k)
      gc hc), gL (histD Q N (ofTrunc p)) =
        ENNReal.ofReal (F c0 (Function.update ks N (κsOf Q (ofTrunc p) N))) := by
    filter_upwards [hbox] with p hp
    obtain ⟨h1, h2⟩ := hist_eq_of_box Q hK' hp hp₀
    rw [hgL]
    dsimp only
    congr 1
    unfold histD
    dsimp only
    rw [h1]
    refine hF _ _ _ fun k hk => (extD_histD Q N (ofTrunc p) k hk).symm.trans ?_
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Function.update_self]
    · rw [Function.update_of_ne hlt.ne]
      exact h2 k hlt
  -- the right side
  have hRae : ∀ᵐ p ∂(cellMeasure (fun l : Fin K => GgS Q N l) (fun k : Fin (K + 1) => GyS Q N k)
      gc hc), gR (histD Q N (ofTrunc p)) =
        ENNReal.ofReal (∑ κ : Q.R.DConf, Q.R.revW (cfgAt Q c0 ks N) κ *
          F c0 (Function.update ks N κ)) := by
    filter_upwards [hbox] with p hp
    obtain ⟨h1, h2⟩ := hist_eq_of_box Q hK' hp hp₀
    rw [hgR]
    dsimp only
    unfold histD
    dsimp only
    have hc : cfgAt Q (c0Of Q (ofTrunc p)) (extD Q fun k : Fin (N + 1) => κsOf Q (ofTrunc p) k.val) N =
        cfgAt Q c0 ks N := by
      rw [h1]
      exact cfgAt_congr Q fun k hk => (extD_histD Q N (ofTrunc p) k hk.le).symm.trans (h2 k hk)
    rw [hc, h1]
    congr 2
    funext κ
    congr 1
    refine hF _ _ _ fun k hk => ?_
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne]
      exact (extD_histD Q N (ofTrunc p) k hk).symm.trans (h2 k hlt)
  rw [lintegral_congr_ae hLae, lintegral_congr_ae hRae, lintegral_const, measure_univ, mul_one]
  have hY : Measurable fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => κsOf Q (ofTrunc p) N :=
    (measurable_κsOf Q N).comp (WP_U6c.measurable_ofTrunc K)
  rw [lintegral_comp_fintype _ hY (fun κ => ENNReal.ofReal (F c0 (Function.update ks N κ)))]
  rw [ENNReal.ofReal_sum_of_nonneg fun κ _ => mul_nonneg (Q.R.revW_nonneg _ _) (hF0 _ _)]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [ENNReal.ofReal_mul (Q.R.revW_nonneg _ _)]
  congr 1
  exact cellMeasure_κsOf_eq Q N K hK gc hc hp₀ κ

/-- **The law of the histories** (B2): the mean over the strip of a function of the initial
configuration and the first `N` decision configurations is its mean `chainE` with the revelation
weights and the law `p0Y` of the initial configuration. -/
theorem lintegral_hist : ∀ (N : ℕ) (F : Q.R.Config → (ℕ → Q.R.DConf) → ℝ),
    (∀ c κs, 0 ≤ F c κs) → (∀ c κs κs', (∀ k < N, κs k = κs' k) → F c κs = F c κs') →
    ∫⁻ q, ENNReal.ofReal (F (c0Of Q q) (κsOf Q q)) ∂(iStrip Q.toP1.G) =
      ENNReal.ofReal (chainE Q (p0Y Q) N F)
  | 0, F, hF0, hF => by
    have := WP_U6a.isProbabilityMeasure_iStrip Q.toP1.G
    have hc : ∀ q, F (c0Of Q q) (κsOf Q q) = F (c0Of Q q) (fun _ => dflt Q) := fun q =>
      hF _ _ _ fun k hk => absurd hk (Nat.not_lt_zero k)
    simp_rw [hc]
    rw [lintegral_comp_fintype _ (measurable_c0Of Q) (fun c => ENNReal.ofReal (F c (fun _ => dflt Q)))]
    unfold chainE
    simp only [Finset.univ_unique, Finset.sum_singleton, Fin.prod_univ_zero, mul_one]
    rw [ENNReal.ofReal_sum_of_nonneg fun c _ => mul_nonneg (p0Y_nonneg Q c) (hF0 _ _)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [ENNReal.ofReal_mul (p0Y_nonneg Q c)]
    have hext : extD Q (default : Fin 0 → Q.R.DConf) = fun _ => dflt Q := by
      funext k
      unfold extD
      rw [dif_neg (Nat.not_lt_zero k)]
    rw [hext]
    congr 1
    unfold p0Y
    rw [ofReal_measureReal (measure_ne_top _ _)]
    rfl
  | N + 1, F, hF0, hF => by
    rw [chainE_succ]
    rw [← lintegral_hist N _ (fun c κs => Finset.sum_nonneg fun κ _ =>
        mul_nonneg (Q.R.revW_nonneg _ _) (hF0 _ _)) (fun c κs κs' h => ?_)]
    · exact lintegral_oneRev Q N F hF0 fun c κs κs' h => hF c κs κs' fun k hk => h k (by omega)
    · rw [cfgAt_congr Q (n := N) h]
      refine Finset.sum_congr rfl fun κ _ => ?_
      congr 1
      refine hF _ _ _ fun k hk => ?_
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hlt
      · rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hlt.ne, Function.update_of_ne hlt.ne, h k hlt]

end Y1

end

end TSPConstant3
