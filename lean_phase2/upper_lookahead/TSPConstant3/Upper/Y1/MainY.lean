/-
Theorem Y1 in Lean (task B4, 16 December 2026), file 16: the expected cost of the rule on three
strips and Theorem Y1 for every problem (item B3 (e) and B4 of RECORD.md Section 5.2; copy of phase 1
`StripSpur/Main.lean` lines 312 to 600 with the boxes of cells of `History.lean`).

* `lenRY_trunc`: the cost of the step `n` reads only the first `w + n + L_y + L_g + 1` gaps and
  heights of the middle strip.
* `lintegral_le_of_boxes`: two functions of the strip that read only its first `K` gaps compare in
  mean if they compare in mean on every box of cells after `s` steps.
* `lintegral_box_le`: on a box of cells after `n + 1` steps, the mean cost of the step `n` over the
  two neighbours is at most the mean cost bound `stepEstY` of the history of the box (decoupling of
  both neighbours, condition (E) and Jensen's inequality, the law of the spur classes).
* `lintegral_lenRY_le`: the expected cost of the first `m` steps is at most `m g + 2 ∑ |V|`.
* `RevProblem.stripY1`, `RevProblem.theoremY1`: Theorem Y1 for every problem.
-/
import TSPConstant3.Upper.Y1.DecoupleY
import TSPConstant3.Upper.Y1.HistInd

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)
open WP_U6a (iPoint iStrip)
open WP_U6c (Samp Samp3 ofTrunc decSum)

noncomputable section

namespace Y1

variable (Q : RevProblem) (V : Q.State → ℝ)

/-! ## The cost of a step reads finitely many variables -/

theorem qualAtY_pt_eq (κ : Q.R.DConf) {pt pt' : ℕ → Pt} {u : ℕ}
    (h : ∀ p < Q.P.d, pt (u + p) = pt' (u + p)) : qualAtY Q κ pt u = qualAtY Q κ pt' u := by
  funext j z
  unfold qualAtY
  rcases Q.P.rowY κ with _ | ⟨δ, e⟩
  · rfl
  · dsimp only
    apply propext
    constructor
    · rintro ⟨p, hpe, hp, hmem⟩
      exact ⟨p, hpe, hp, by rwa [← h p hp]⟩
    · rintro ⟨p, hpe, hp, hmem⟩
      exact ⟨p, hpe, hp, by rwa [h p hp]⟩

theorem spurClassY_pt_eq (κ : Q.R.DConf) {pt pt' : ℕ → Pt} {u : ℕ}
    (h : ∀ p < Q.P.d, pt (u + p) = pt' (u + p)) (r : Samp) :
    spurClassY Q κ pt r u = spurClassY Q κ pt' r u := by
  unfold spurClassY
  rw [qualAtY_pt_eq Q κ h]

theorem tgtIdxY_pt_eq (κ : Q.R.DConf) {pt pt' : ℕ → Pt} {u : ℕ}
    (h : ∀ p < Q.P.d, pt (u + p) = pt' (u + p)) (r : Samp) :
    tgtIdxY Q κ pt r u = tgtIdxY Q κ pt' r u := by
  unfold tgtIdxY
  rw [spurClassY_pt_eq Q κ h r, qualAtY_pt_eq Q κ h]

theorem lenStepY_pt_congr {c0 : Q.R.Config} {κs : ℕ → Q.R.DConf} {Js : ℕ → ℕ} {pt pt' : ℕ → Pt}
    {n : ℕ} (h : ∀ j ≤ Q.R.w + n, pt j = pt' j) (z : Pt) :
    lenStepY Q V c0 κs Js pt z n = lenStepY Q V c0 κs Js pt' z n := by
  unfold lenStepY
  rw [choiceLen_eqY Q pt n, choiceLen_eqY Q pt' n, h (Q.R.w + n - Q.P.d) (by omega)]
  congr 1
  congr 1
  refine List.map_congr_left fun e _ => ?_
  rw [h _ (by omega), h _ (by omega)]

theorem lenGenY_κ_congr {c0 : Q.R.Config} {κs κs' : ℕ → Q.R.DConf} {n : ℕ}
    (h : ∀ k ≤ n, κs k = κs' k) (pt : ℕ → Pt) (sm sp : SideY) :
    lenGenY Q V c0 κs pt sm sp n = lenGenY Q V c0 κs' pt sm sp n := by
  unfold lenGenY
  have hJ : ∀ k ≤ n, combJY Q κs sm sp k = combJY Q κs' sm sp k := by
    intro k hk
    unfold combJY
    rw [h k hk]
  rw [h n le_rfl]
  exact lenStepY_congr Q V h hJ pt _

/-- The cost of the step `n` reads the initial configuration, the decision configurations of the
steps `k ≤ n` and the vertices `j ≤ w + n` of the middle strip. -/
theorem lenRY_congr_q {q q' : Samp} {n : ℕ} (hc : c0Of Q q = c0Of Q q')
    (hκ : ∀ k ≤ n, κsOf Q q k = κsOf Q q' k) (hpt : ∀ j ≤ Q.R.w + n, iPoint q j = iPoint q' j)
    (rm rp : Samp) : lenRY Q V q rm rp n = lenRY Q V q' rm rp n := by
  have hpt' : ∀ k ≤ n, ∀ p < Q.P.d, iPoint q (uOf Q k + p) = iPoint q' (uOf Q k + p) :=
    fun k hk p hp => hpt _ (by unfold uOf; have := Q.P.d_le; omega)
  have hS : ∀ r : Samp, ∀ k ≤ n, SideAgreeY Q (realSideY Q (κsOf Q q) (iPoint q) r)
      (realSideY Q (κsOf Q q') (iPoint q') r) k := by
    intro r k hk
    refine ⟨?_, fun _ => ?_⟩
    · change spurClassY Q (κsOf Q q k) (iPoint q) r (uOf Q k) =
        spurClassY Q (κsOf Q q' k) (iPoint q') r (uOf Q k)
      rw [hκ k hk]
      exact spurClassY_pt_eq Q _ (hpt' k hk) r
    · change iPoint r (tgtIdxY Q (κsOf Q q k) (iPoint q) r (uOf Q k)) =
        iPoint r (tgtIdxY Q (κsOf Q q' k) (iPoint q') r (uOf Q k))
      rw [hκ k hk, tgtIdxY_pt_eq Q _ (hpt' k hk) r]
  rw [lenRY_eq_lenGenY, lenRY_eq_lenGenY, hc]
  rw [lenGenY_congr Q V (iPoint q) (sm' := realSideY Q (κsOf Q q') (iPoint q') rm)
    (sp' := realSideY Q (κsOf Q q') (iPoint q') rp) fun k hk => by
      split_ifs
      · exact hS rp k hk
      · exact hS rm k hk]
  rw [lenGenY_κ_congr Q V hκ]
  unfold lenGenY
  exact lenStepY_pt_congr Q V hpt _

theorem iPoint_trunc {K j : ℕ} (q : Samp) (hj : j ≤ K) :
    iPoint (ofTrunc (WP_U6a.truncStrip K q)) j = iPoint q j := by
  unfold iPoint ofTrunc WP_U6a.truncStrip
  refine Prod.ext ?_ ?_
  · change ∑ l ∈ range j, WP_U3.extR (fun i : Fin K => q.1 i.val) l = ∑ l ∈ range j, q.1 l
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [WP_U3.extR_of_lt _ (by omega)]
  · change WP_U3.extR (fun i : Fin (K + 1) => q.2 i.val) j = q.2 j
    rw [WP_U3.extR_of_lt _ (by omega)]

/-- **Truncation**: the cost of the step `n` only depends on the first `K` gaps and `K + 1` heights
of the middle strip, `K ≥ w + n + L_y + L_g + 1`. -/
theorem lenRY_trunc (n : ℕ) {K : ℕ} (hK : Q.R.w + n + Q.R.Ly + Q.R.Lg + 1 ≤ K) (q rm rp : Samp) :
    lenRY Q V q rm rp n = lenRY Q V (ofTrunc (WP_U6a.truncStrip K q)) rm rp n := by
  refine lenRY_congr_q Q V ?_ (fun k hk => ?_) (fun j hj => (iPoint_trunc q (by omega)).symm) rm rp
  · unfold c0Of
    rw [Ycfg_trunc Q (N := n) hK q (v := Q.R.w - 1) (by omega)]
  · unfold κsOf
    rw [Ycfg_trunc Q (N := n) hK q (v := Q.R.w + k) (by omega)]

/-! ## Boxes of cells -/

/-- A finite strip in a box has nonnegative gaps and heights in `[0, h)`, continued by `0`. -/
theorem ofTrunc_good {K s : ℕ} {gc : (l : Fin K) → Fin (GgS Q s l).Ng}
    {hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny} {p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)}
    (hp : InBox Q s gc hc p) :
    (∀ l, 0 ≤ (ofTrunc p).1 l) ∧ ∀ j, (ofTrunc p).2 j ∈ Ico 0 Q.R.h := by
  constructor
  · intro l
    change 0 ≤ WP_U3.extR p.1 l
    unfold WP_U3.extR
    split_ifs with hl
    · exact gapSet_subset_Ici' _ _ (hp.1 ⟨l, hl⟩)
    · exact le_rfl
  · intro j
    change WP_U3.extR p.2 j ∈ Ico 0 Q.R.h
    unfold WP_U3.extR
    split_ifs with hj
    · have h1 := heightSet_subset_Ico _ _ (hp.2 ⟨j, hj⟩)
      rwa [GyS_h] at h1
    · exact ⟨le_rfl, Q.R.h_pos⟩

/-- On a box of cells after `n + 1` steps, the cells of the variables that the decision
configuration of the step `n` reads are the cells of that configuration. -/
theorem cellsAt_box {n K : ℕ} (hK : Q.R.w + (n + 1) + Q.R.Ly + Q.R.Lg ≤ K)
    (gc : (l : Fin K) → Fin (GgS Q (n + 1) l).Ng)
    (hc : (k : Fin (K + 1)) → Fin (GyS Q (n + 1) k).Ny)
    {p₀ : (Fin K → ℝ) × (Fin (K + 1) → ℝ)} (hp₀ : InBox Q (n + 1) gc hc p₀) :
    CellsAt Q (fun l : Fin K => GgS Q (n + 1) l) (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc
      (κsOf Q (ofTrunc p₀) n) n where
  le := by omega
  gh l := GgS_h Q (n + 1) l
  yh k := GyS_h Q (n + 1) k
  gap l a ha hl := by
    have hw := Q.R.w_pos
    have hG : GgS Q (n + 1) l = Q.R.Gg (Q.R.gIdx a ha) := by
      unfold GgS
      rw [if_pos (by omega)]
      congr 1
      unfold gAgeS RevGrids.gIdx
      apply Fin.ext
      dsimp only
      omega
    obtain ⟨b, hb⟩ := cell_transport_g hG (gc l)
    rw [hb]
    congr 1
    have hmem := hp₀.1 l
    rw [hb] at hmem
    change b = gCell (Q.R.Gg (Q.R.gIdx a ha))
      (WP_U3.extR p₀.1 (Q.R.w + n + Q.R.Lg - (Q.R.gIdx a ha).val - 1))
    rw [show Q.R.w + n + Q.R.Lg - (Q.R.gIdx a ha).val - 1 = l.val by
      unfold RevGrids.gIdx; dsimp only; omega, WP_U3.extR_of_lt _ l.isLt]
    exact (gCell_eq_of_subset subset_rfl hmem).symm
  hgt k a ha hk := by
    have hw := Q.R.w_pos
    have hG : GyS Q (n + 1) k = Q.R.Gy (Q.R.yIdx a ha) := by
      unfold GyS
      rw [if_pos (by omega)]
      congr 1
      unfold yAgeS RevGrids.yIdx
      apply Fin.ext
      dsimp only
      omega
    obtain ⟨b, hb⟩ := cell_transport_y hG (hc k)
    rw [hb]
    congr 1
    have hmem := hp₀.2 k
    rw [hb] at hmem
    change b = hCell (Q.R.Gy (Q.R.yIdx a ha))
      (WP_U3.extR p₀.2 (Q.R.w + n + Q.R.Ly - (Q.R.yIdx a ha).val))
    rw [show Q.R.w + n + Q.R.Ly - (Q.R.yIdx a ha).val = k.val by
      unfold RevGrids.yIdx; dsimp only; omega, WP_U3.extR_of_lt _ k.isLt]
    exact (hCell_eq_of_subset subset_rfl hmem).symm

/-- The mean of a function of the strip that reads only its first `K` gaps and `K + 1` heights,
as a mixture over the boxes of cells after `s` steps. -/
theorem lintegral_eq_boxes (s K : ℕ) {G : Samp → ℝ≥0∞} (hG : Measurable G)
    (ht : ∀ q, G q = G (ofTrunc (WP_U6a.truncStrip K q))) :
    ∫⁻ q, G q ∂(iStrip Q.toP1.G) =
      ∑ gc : (l : Fin K) → Fin (GgS Q s l).Ng, ∑ hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny,
        ENNReal.ofReal ((∏ l : Fin K, (GgS Q s l).pGap (gc l)) *
          ∏ k : Fin (K + 1), (GyS Q s k).pHeight (hc k)) *
          ∫⁻ p, G (ofTrunc p) ∂(cellMeasure (fun l : Fin K => GgS Q s l)
            (fun k : Fin (K + 1) => GyS Q s k) gc hc) :=
  calc ∫⁻ q, G q ∂(iStrip Q.toP1.G)
      = ∫⁻ q, G (ofTrunc (WP_U6a.truncStrip K q)) ∂(iStrip Q.toP1.G) := lintegral_congr ht
    _ = ∫⁻ p, G (ofTrunc p) ∂(WP_U3.stripMeasure Q.toP1.G K) :=
        (WP_U6a.measurePreserving_truncStrip Q.toP1.G K).lintegral_comp
          (hG.comp (WP_U6c.measurable_ofTrunc K))
    _ = _ := lintegral_stripMeasure_cells Q.toP1.G (fun l : Fin K => GgS Q s l)
          (fun k : Fin (K + 1) => GyS Q s k) (fun l => GgS_h Q s l) (fun k => GyS_h Q s k) _

/-- Two functions of the strip that read only its first `K` gaps and `K + 1` heights compare in
mean if they compare in mean on every box of cells after `s` steps. -/
theorem lintegral_le_of_boxes (s K : ℕ) {G1 G2 : Samp → ℝ≥0∞} (hG1 : Measurable G1)
    (hG2 : Measurable G2) (ht1 : ∀ q, G1 q = G1 (ofTrunc (WP_U6a.truncStrip K q)))
    (ht2 : ∀ q, G2 q = G2 (ofTrunc (WP_U6a.truncStrip K q)))
    (h : ∀ (gc : (l : Fin K) → Fin (GgS Q s l).Ng) (hc : (k : Fin (K + 1)) → Fin (GyS Q s k).Ny),
      ∫⁻ p, G1 (ofTrunc p) ∂(cellMeasure (fun l : Fin K => GgS Q s l)
          (fun k : Fin (K + 1) => GyS Q s k) gc hc) ≤
        ∫⁻ p, G2 (ofTrunc p) ∂(cellMeasure (fun l : Fin K => GgS Q s l)
          (fun k : Fin (K + 1) => GyS Q s k) gc hc)) :
    ∫⁻ q, G1 q ∂(iStrip Q.toP1.G) ≤ ∫⁻ q, G2 q ∂(iStrip Q.toP1.G) := by
  rw [lintegral_eq_boxes Q s K hG1 ht1, lintegral_eq_boxes Q s K hG2 ht2]
  exact Finset.sum_le_sum fun gc _ => Finset.sum_le_sum fun hc _ => mul_le_mul' le_rfl (h gc hc)

/-! ## The bound on a box -/

/-- The cost bound of the step `n` given the history: its mean over the spur classes. -/
def stepEstY (n : ℕ) (c : Q.R.Config) (κs : ℕ → Q.R.DConf) : ℝ :=
  jMean Q κs (n + 1) fun Js => runEstY Q V c κs Js n

theorem stepEstY_nonneg (hcost : Q.IsCellEdgeBound) (n : ℕ) (c : Q.R.Config)
    (κs : ℕ → Q.R.DConf) : 0 ≤ stepEstY Q V n c κs :=
  calc (0 : ℝ) = jMean Q κs (n + 1) fun _ => 0 := (jMean_const Q κs (n + 1) 0).symm
    _ ≤ _ := jMean_mono Q κs (n + 1) fun Js => runEstY_nonneg Q V hcost c κs Js n

theorem stepEstY_congr {n : ℕ} {c : Q.R.Config} {κs κs' : ℕ → Q.R.DConf}
    (h : ∀ k < n + 1, κs k = κs' k) : stepEstY Q V n c κs = stepEstY Q V n c κs' := by
  unfold stepEstY
  exact jMean_congr Q h fun Js => runEstY_congr Q V (fun k hk => h k (by omega)) fun _ _ => rfl

/-- **The bound on a box** (Steps 1 and 2 of the proof of Proposition Y1.11): on a box of cells
after `n + 1` steps, the mean over the two neighbours of the cost of the step `n` is at most the
cost bound `stepEstY` of the history, in mean over the box. -/
theorem lintegral_box_le (hcost : Q.IsCellEdgeBound) {n K : ℕ}
    (hK : Q.R.w + (n + 1) + Q.R.Ly + Q.R.Lg ≤ K)
    (gc : (l : Fin K) → Fin (GgS Q (n + 1) l).Ng)
    (hc : (k : Fin (K + 1)) → Fin (GyS Q (n + 1) k).Ny) {H : Samp → ℝ≥0∞}
    (hHz : ∀ q, H q = ∫⁻ rm, ∫⁻ rp, ENNReal.ofReal (lenRY Q V q rm rp n)
      ∂(iStrip Q.toP1.G) ∂(iStrip Q.toP1.G)) :
    ∫⁻ p, H (ofTrunc p) ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
        (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc) ≤
      ∫⁻ p, ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc p)) (κsOf Q (ofTrunc p)))
        ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
          (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc) := by
  obtain ⟨p₀, hp₀⟩ := exists_inBox Q gc hc
  have hbox : ∀ᵐ p ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
      (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc), InBox Q (n + 1) gc hc p :=
    ae_cellMeasure_mem _ _ gc hc
  have hgood₀ := ofTrunc_good Q hp₀
  -- the right side is constant on the box
  have hR : ∫⁻ p, ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc p)) (κsOf Q (ofTrunc p)))
      ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
        (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc) =
      ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))) := by
    have hae : ∀ᵐ p ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
        (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc),
        ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc p)) (κsOf Q (ofTrunc p))) =
          ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))) := by
      filter_upwards [hbox] with p hp
      obtain ⟨h1, h2⟩ := hist_eq_of_box Q hK hp hp₀
      rw [h1, stepEstY_congr Q V h2]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  rw [hR]
  -- the left side: decoupling of both neighbours, with the history of the box
  have hL : ∀ᵐ p ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
      (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc), H (ofTrunc p) =
      decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
        winClY Q (κsOf Q (ofTrunc p₀)) true (n + 1) v.val) (fun kp yp =>
        decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
          winClY Q (κsOf Q (ofTrunc p₀)) false (n + 1) v.val) (fun km ym =>
          ENNReal.ofReal (lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
            (WP_U3.stripPoint p) (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) km ym)
            (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) kp yp) n))) := by
    filter_upwards [hbox] with p hp
    obtain ⟨h1, h2⟩ := hist_eq_of_box Q hK hp hp₀
    obtain ⟨hq0, hy⟩ := ofTrunc_good Q hp
    rw [hHz]
    simp_rw [lenRY_eq_lenGenY]
    rw [lintegral_two_sidesY Q V hq0 hy (c0Of Q (ofTrunc p)) n, h1]
    have hw1 : ∀ up v, winClY Q (κsOf Q (ofTrunc p)) up (n + 1) v =
        winClY Q (κsOf Q (ofTrunc p₀)) up (n + 1) v := fun up v => winClY_congr Q h2 up v
    simp_rw [hw1]
    congr 1
    funext kp yp
    congr 1
    funext km ym
    rw [lenGenY_dec_congr Q V (fun k hk => h2 k (by omega))]
    rfl
  rw [lintegral_congr_ae hL]
  -- the mean over the box inside the sums over the families
  have hspt := WP_U6c.measurable_stripPoint K
  have hm1 : ∀ kp : Fin (Q.R.w - 1 + (n + 1)) → ℕ, Measurable (Function.uncurry fun
      (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ))
      (yp : (v : Fin (Q.R.w - 1 + (n + 1))) → Fin (kp v) → Pt) =>
        decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
          winClY Q (κsOf Q (ofTrunc p₀)) false (n + 1) v.val) (fun km ym =>
          ENNReal.ofReal (lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
            (WP_U3.stripPoint p) (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) km ym)
            (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) kp yp) n))) := by
    intro kp
    refine WP_U6c.measurable_decSum (F := fun (x : ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) ×
      ((v : Fin (Q.R.w - 1 + (n + 1))) → Fin (kp v) → Pt)) km ym =>
        ENNReal.ofReal (lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
          (WP_U3.stripPoint x.1) (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint x.1) km ym)
          (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint x.1) kp x.2) n)) fun km => ?_
    have hpt : Measurable fun x : (((Fin K → ℝ) × (Fin (K + 1) → ℝ)) ×
        ((v : Fin (Q.R.w - 1 + (n + 1))) → Fin (kp v) → Pt)) ×
        ((v : Fin (Q.R.w - 1 + (n + 1))) → Fin (km v) → Pt) => WP_U3.stripPoint x.1.1 :=
      hspt.comp (measurable_fst.comp measurable_fst)
    refine Measurable.ennreal_ofReal ?_
    exact measurable_lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) hpt
      (sm := fun x => decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint x.1.1) km x.2)
      (sp := fun x => decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint x.1.1) kp x.1.2)
      (fun k => (measurable_decJY Q (κsOf Q (ofTrunc p₀) k) km (uOf Q k)).comp measurable_snd)
      (fun k => measurable_decZY Q (κsOf Q (ofTrunc p₀)) km hpt measurable_snd k)
      (fun k => (measurable_decJY Q (κsOf Q (ofTrunc p₀) k) kp (uOf Q k)).comp
        (measurable_snd.comp measurable_fst))
      (fun k => measurable_decZY Q (κsOf Q (ofTrunc p₀)) kp hpt
        (measurable_snd.comp measurable_fst) k) n
  rw [WP_U6c.lintegral_decSum _ hm1]
  have hinner : ∀ (kp : Fin (Q.R.w - 1 + (n + 1)) → ℕ)
      (yp : (v : Fin (Q.R.w - 1 + (n + 1))) → Fin (kp v) → Pt),
      ∫⁻ p, decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
          winClY Q (κsOf Q (ofTrunc p₀)) false (n + 1) v.val) (fun km ym =>
          ENNReal.ofReal (lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
            (WP_U3.stripPoint p) (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) km ym)
            (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) kp yp) n))
        ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
          (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc) =
      decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
          winClY Q (κsOf Q (ofTrunc p₀)) false (n + 1) v.val) (fun km ym =>
        ∫⁻ p, ENNReal.ofReal (lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
            (WP_U3.stripPoint p) (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) km ym)
            (decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint p) kp yp) n)
          ∂(cellMeasure (fun l : Fin K => GgS Q (n + 1) l)
            (fun k : Fin (K + 1) => GyS Q (n + 1) k) gc hc)) := by
    intro kp yp
    refine WP_U6c.lintegral_decSum _ fun km => ?_
    have hpt : Measurable fun x : ((Fin K → ℝ) × (Fin (K + 1) → ℝ)) ×
        ((v : Fin (Q.R.w - 1 + (n + 1))) → Fin (km v) → Pt) => WP_U3.stripPoint x.1 :=
      hspt.comp measurable_fst
    refine Measurable.ennreal_ofReal ?_
    exact measurable_lenGenY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) hpt
      (sm := fun x => decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint x.1) km x.2)
      (sp := fun x => decSideY Q (κsOf Q (ofTrunc p₀)) (WP_U3.stripPoint x.1) kp yp)
      (fun k => (measurable_decJY Q (κsOf Q (ofTrunc p₀) k) km (uOf Q k)).comp measurable_snd)
      (fun k => measurable_decZY Q (κsOf Q (ofTrunc p₀)) km hpt measurable_snd k)
      (fun _ => measurable_const)
      (fun k => measurable_decZY Q (κsOf Q (ofTrunc p₀)) kp hpt measurable_const k) n
  simp_rw [hinner]
  have hF2 : ∀ js js' : ℕ → ℕ, (∀ k < n + 1, js k = js' k) →
      ENNReal.ofReal (runEstY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) js n) =
        ENNReal.ofReal (runEstY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) js' n) :=
    fun js js' h => congrArg ENNReal.ofReal
      (runEstY_congr Q V (fun _ _ => rfl) fun k hk => h k (by omega))
  have hC := cellsAt_box Q hK gc hc hp₀
  calc _ ≤ decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
          winClY Q (κsOf Q (ofTrunc p₀)) true (n + 1) v.val) (fun kp yp =>
        decSum Q.toP1.G (fun v : Fin (Q.R.w - 1 + (n + 1)) =>
          winClY Q (κsOf Q (ofTrunc p₀)) false (n + 1) v.val) (fun km ym =>
          ENNReal.ofReal (runEstY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
            (jsDecY Q (κsOf Q (ofTrunc p₀)) km ym kp yp) n))) := by
        refine WP_U6c.decSum_mono fun kp yp => WP_U6c.decSum_mono fun km ym => ?_
        exact lintegral_lenGenY_step_le Q V hcost (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) hC
          km ym kp yp
    _ = ∑ Jv : Fin (n + 1) → Fin (Q.P.Nθ + 2),
          (∏ k : Fin (n + 1), ENNReal.ofReal (Q.P.spurWY (κsOf Q (ofTrunc p₀) k) (Jv k).val)) *
            ENNReal.ofReal (runEstY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))
              (extJ Q Jv) n) :=
        decSum_two_lawY Q hgood₀.2 (n + 1)
          (fun js => ENNReal.ofReal (runEstY Q V (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀)) js n))
          (fun _ => ENNReal.ofReal_ne_top) hF2
    _ = ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc p₀)) (κsOf Q (ofTrunc p₀))) := by
        unfold stepEstY jMean
        rw [ENNReal.ofReal_sum_of_nonneg fun Jv _ => mul_nonneg
          (jMean_weight_nonneg Q (κsOf Q (ofTrunc p₀)) Jv) (runEstY_nonneg Q V hcost _ _ _ _)]
        refine Finset.sum_congr rfl fun Jv _ => ?_
        rw [ENNReal.ofReal_mul (jMean_weight_nonneg Q (κsOf Q (ofTrunc p₀)) Jv),
          ENNReal.ofReal_prod_of_nonneg fun k _ => Q.P.spurWY_nonneg _ _]

/-! ## The expected cost of the first `m` steps -/

theorem sum_p0Y : ∑ c, p0Y Q c = 1 := by
  have h := lintegral_comp_fintype (iStrip Q.toP1.G) (measurable_c0Of Q) (fun _ => (1 : ℝ≥0∞))
  simp only [mul_one, lintegral_const, measure_univ, one_mul] at h
  unfold p0Y
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun c _ => measure_ne_top _ _)]
  change (∑ c, iStrip Q.toP1.G (c0Of Q ⁻¹' {c})).toReal = 1
  rw [← h, ENNReal.toReal_one]

/-- **The expected cost of the step `n`** on three independent infinite strips is at most the mean
`estMean` of its cost bound. -/
theorem lintegral_lenRY_step_le (hcost : Q.IsCellEdgeBound) (n : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (lenRY Q V ω.1 ω.2.1 ω.2.2 n)
        ∂((iStrip Q.toP1.G).prod ((iStrip Q.toP1.G).prod (iStrip Q.toP1.G))) ≤
      ENNReal.ofReal (estMean Q V (p0Y Q) n) := by
  obtain ⟨K, hKdef⟩ : ∃ K, K = Q.R.w + n + Q.R.Ly + Q.R.Lg + 1 := ⟨_, rfl⟩
  have hK : Q.R.w + (n + 1) + Q.R.Ly + Q.R.Lg ≤ K := by omega
  have hKn : Q.R.w + n + Q.R.Ly + Q.R.Lg + 1 ≤ K := by omega
  obtain ⟨f, hf_def⟩ : ∃ f : Samp × Samp × Samp → ℝ≥0∞,
      f = fun ω => ENNReal.ofReal (lenRY Q V ω.1 ω.2.1 ω.2.2 n) := ⟨_, rfl⟩
  have hf : Measurable f := by
    rw [hf_def]
    exact (measurable_lenRY Q V n).ennreal_ofReal
  rw [← hf_def, lintegral_prod f hf.aemeasurable]
  obtain ⟨H, hH_def⟩ : ∃ H : Samp → ℝ≥0∞,
      H = fun q => ∫⁻ z, f (q, z) ∂((iStrip Q.toP1.G).prod (iStrip Q.toP1.G)) := ⟨_, rfl⟩
  have hH : Measurable H := by
    rw [hH_def]
    exact hf.lintegral_prod_right'
  have hHz : ∀ q, H q = ∫⁻ rm, ∫⁻ rp, ENNReal.ofReal (lenRY Q V q rm rp n)
      ∂(iStrip Q.toP1.G) ∂(iStrip Q.toP1.G) := fun q => by
    have h1 : H q = ∫⁻ rm, ∫⁻ rp, f (q, (rm, rp)) ∂(iStrip Q.toP1.G) ∂(iStrip Q.toP1.G) := by
      rw [hH_def]
      exact lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
    rw [h1]
    simp only [hf_def]
  have hHtr : ∀ q, H q = H (ofTrunc (WP_U6a.truncStrip K q)) := fun q => by
    rw [hHz, hHz]
    refine lintegral_congr fun rm => lintegral_congr fun rp => ?_
    rw [lenRY_trunc Q V n hKn q rm rp]
  have hG2m : Measurable fun q => ENNReal.ofReal (stepEstY Q V n (c0Of Q q) (κsOf Q q)) := by
    have heq : (fun q => ENNReal.ofReal (stepEstY Q V n (c0Of Q q) (κsOf Q q))) =
        (fun d : Q.R.Config × (Fin (n + 1) → Q.R.DConf) =>
          ENNReal.ofReal (stepEstY Q V n d.1 (extD Q d.2))) ∘ histD Q n := by
      funext q
      change ENNReal.ofReal (stepEstY Q V n (c0Of Q q) (κsOf Q q)) =
        ENNReal.ofReal (stepEstY Q V n (histD Q n q).1 (extD Q (histD Q n q).2))
      rw [stepEstY_congr Q V (fun k hk => extD_histD Q n q k (by omega))]
      rfl
    rw [heq]
    exact (measurable_of_countable _).comp (measurable_histD Q n)
  have hG2tr : ∀ q, ENNReal.ofReal (stepEstY Q V n (c0Of Q q) (κsOf Q q)) =
      ENNReal.ofReal (stepEstY Q V n (c0Of Q (ofTrunc (WP_U6a.truncStrip K q)))
        (κsOf Q (ofTrunc (WP_U6a.truncStrip K q)))) := fun q => by
    have hc : c0Of Q (ofTrunc (WP_U6a.truncStrip K q)) = c0Of Q q := by
      unfold c0Of
      rw [Ycfg_trunc Q (N := n) hKn q (v := Q.R.w - 1) (by omega)]
    rw [hc, stepEstY_congr Q V (κs := κsOf Q q) (κs' := κsOf Q (ofTrunc (WP_U6a.truncStrip K q)))
      fun k hk => ?_]
    unfold κsOf
    rw [Ycfg_trunc Q (N := n) hKn q (v := Q.R.w + k) (by omega)]
  calc ∫⁻ q, ∫⁻ z, f (q, z) ∂((iStrip Q.toP1.G).prod (iStrip Q.toP1.G)) ∂(iStrip Q.toP1.G)
      = ∫⁻ q, H q ∂(iStrip Q.toP1.G) := by rw [hH_def]
    _ ≤ ∫⁻ q, ENNReal.ofReal (stepEstY Q V n (c0Of Q q) (κsOf Q q)) ∂(iStrip Q.toP1.G) :=
        lintegral_le_of_boxes Q (n + 1) K hH hG2m hHtr hG2tr fun gc hc =>
          lintegral_box_le Q V hcost hK gc hc hHz
    _ = ENNReal.ofReal (estMean Q V (p0Y Q) n) :=
        lintegral_hist Q (n + 1) (stepEstY Q V n) (fun c κs => stepEstY_nonneg Q V hcost n c κs)
          (fun c κs κs' h => stepEstY_congr Q V h)

/-- **The expected cost of the first `m` steps** (Proposition Y1.11, the field `lintegral_len_le`
of `WP_U6s.StripSpurBound`): under (E) and (Y1) at every decision state, the expected cost of the
first `m` steps of the rule on three independent infinite strips is at most `m g + 2 ∑ |V|`. -/
theorem lintegral_lenRY_le (hcost : Q.IsCellEdgeBound) {g : ℝ}
    (hcert : ∀ s, Q.certOpY V s ≤ V s + g) (m : ℕ) :
    ∫⁻ ω, ENNReal.ofReal (∑ n ∈ range m, lenRY Q V ω.1 ω.2.1 ω.2.2 n)
        ∂((iStrip Q.toP1.G).prod ((iStrip Q.toP1.G).prod (iStrip Q.toP1.G))) ≤
      ENNReal.ofReal (m * g + 2 * ∑ s, |V s|) := by
  have hp1 := sum_p0Y Q
  have hp0 := p0Y_nonneg Q
  have hE0 : ∀ n, 0 ≤ estMean Q V (p0Y Q) n := fun n => by
    have h := chainE_mono Q hp0 (n + 1) (F := fun _ _ => (0 : ℝ)) (G := stepEstY Q V n)
      fun c κs => stepEstY_nonneg Q V hcost n c κs
    rw [chainE_const Q hp1] at h
    exact h
  calc ∫⁻ ω, ENNReal.ofReal (∑ n ∈ range m, lenRY Q V ω.1 ω.2.1 ω.2.2 n)
        ∂((iStrip Q.toP1.G).prod ((iStrip Q.toP1.G).prod (iStrip Q.toP1.G)))
      = ∫⁻ ω, ∑ n ∈ range m, ENNReal.ofReal (lenRY Q V ω.1 ω.2.1 ω.2.2 n)
        ∂((iStrip Q.toP1.G).prod ((iStrip Q.toP1.G).prod (iStrip Q.toP1.G))) :=
        lintegral_congr fun ω => ENNReal.ofReal_sum_of_nonneg fun n _ => lenRY_nonneg Q V _ _ _ n
    _ = ∑ n ∈ range m, ∫⁻ ω, ENNReal.ofReal (lenRY Q V ω.1 ω.2.1 ω.2.2 n)
        ∂((iStrip Q.toP1.G).prod ((iStrip Q.toP1.G).prod (iStrip Q.toP1.G))) :=
        lintegral_finsetSum _ fun n _ => (measurable_lenRY Q V n).ennreal_ofReal
    _ ≤ ∑ n ∈ range m, ENNReal.ofReal (estMean Q V (p0Y Q) n) :=
        Finset.sum_le_sum fun n _ => lintegral_lenRY_step_le Q V hcost n
    _ = ENNReal.ofReal (∑ n ∈ range m, estMean Q V (p0Y Q) n) :=
        (ENNReal.ofReal_sum_of_nonneg fun n _ => hE0 n).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (sum_estMean_le Q V hp0 hp1 hcert m)

end Y1

namespace RevProblem

/-- **The strip proposition** (Proposition Y1.11) for every problem. -/
theorem stripY1 (Q : RevProblem) : Q.StripY1 := by
  intro hcost V g hcert
  refine ⟨{ C := 2 * ∑ s, |V s|
            L := (Y1.maxEdgesY Q : ℝ) + 4
            C_nonneg := by positivity
            L_nonneg := by positivity
            len := fun ω n => Y1.lenRY Q V ω.1 ω.2.1 ω.2.2 n
            measurable_len := fun n => Y1.measurable_lenRY Q V n
            len_nonneg := fun ω n => Y1.lenRY_nonneg Q V ω.1 ω.2.1 ω.2.2 n
            len_le := fun ω hω n => Y1.lenRY_le Q V ω.1 ω.2.1 ω.2.2 hω.1.1 hω.1.2 n
            path := fun ω hω K => ?_
            lintegral_len_le := fun m => Y1.lintegral_lenRY_le Q V hcost hcert m }⟩
  obtain ⟨P, Sp, tgt, h⟩ := Y1.path_lenRY Q V ω.1 ω.2.1 ω.2.2 hω.1.1 hω.1.2 K
  exact ⟨P, Sp, tgt, h⟩

/-- **Theorem Y1** for every problem: the statement `TheoremY1` of `Statements.lean` holds without
any hypothesis on the problem. -/
theorem theoremY1 (Q : RevProblem) : Q.TheoremY1 :=
  Q.theoremY1_of_stripY1 Q.stripY1

end RevProblem

end

end TSPConstant3
