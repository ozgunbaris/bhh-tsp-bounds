/-
Theorem Y1 in Lean (task B3, 16 December 2026), file 14: the expected cost of one step on a box of
cells (item B3 (d) of RECORD.md Section 5.2; copy of phase 1 `StripSpur/Bound.lean` for a grid per
variable).

* `CellsAt`: the cells of a box agree with the cells of the decision configuration `κ` of the step
  `n` on the variables that `κ` reads (the gap of age `a < w` is the gap `w + n - a - 1`, the height
  of age `a ≤ w` is the height of the vertex `w + n - a`).
* `lintegral_edgeY_le`, `lintegral_choiceLenY_le`: condition (E) on a box; the edges of a choice
  cost at most `c̄(κ, σ)` in mean.
* `lintegral_sqrt_spurY`: Jensen's inequality for the doubled edge through the cell laws of `κ`.
* `lintegral_spurEdgeY_le`: the doubled edge to the target read in the families costs at most
  `θ_J` in mean (the target qualifies at the level `J`).
* `lintegral_lenGenY_step_le`: the mean cost of the step `n` on a box, for given families of the
  windows of both neighbours, is at most the cost bound `runEstY` of the rule.
-/
import TSPConstant3.Upper.Y1.LawY

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant3

open TSPConstant
open BHHBounds (Pt euclidDist)
open WP_U6c (natFindD natFindD_spec natFindD_of_not lamOf lexMin trX winPts winPts_finite
  lexLeast_lexMin)

noncomputable section

namespace Y1

/-- The cells of a box agree with the cells of the decision configuration `κ` of the step `n` on
the variables that `κ` reads at the present vertices. -/
structure CellsAt (Q : RevProblem) {K : ℕ} (GgL : Fin K → StripGrid) (GyL : Fin (K + 1) → StripGrid)
    (gc : (l : Fin K) → Fin (GgL l).Ng) (hc : (k : Fin (K + 1)) → Fin (GyL k).Ny)
    (κ : Q.R.DConf) (n : ℕ) : Prop where
  le : Q.R.w + n ≤ K
  gh : ∀ l, (GgL l).h = Q.R.h
  yh : ∀ k, (GyL k).h = Q.R.h
  gap : ∀ (l : Fin K) (a : ℕ) (ha : a < Q.R.w), l.val + a + 1 = Q.R.w + n →
    (GgL l).gapSet (gc l) = (Q.R.Gg (Q.R.gIdx a ha)).gapSet (κ.2 (Q.R.gIdx a ha))
  hgt : ∀ (k : Fin (K + 1)) (a : ℕ) (ha : a ≤ Q.R.w), k.val + a = Q.R.w + n →
    (GyL k).heightSet (hc k) = (Q.R.Gy (Q.R.yIdx a ha)).heightSet (κ.1 (Q.R.yIdx a ha))

variable {Q : RevProblem} {K : ℕ} {GgL : Fin K → StripGrid} {GyL : Fin (K + 1) → StripGrid}
  {gc : (l : Fin K) → Fin (GgL l).Ng} {hc : (k : Fin (K + 1)) → Fin (GyL k).Ny} {κ : Q.R.DConf}
  {n : ℕ}

theorem CellsAt.gapLaw (hC : CellsAt Q GgL GyL gc hc κ n) (l : Fin K) (a : ℕ) (ha : a < Q.R.w)
    (hl : l.val + a + 1 = Q.R.w + n) :
    (GgL l).gapClassLaw (gc l) = (Q.R.Gg (Q.R.gIdx a ha)).gapClassLaw (κ.2 (Q.R.gIdx a ha)) :=
  gapClassLaw_eq_of_gapSet_eq ((hC.gh l).trans (Q.R.hg _).symm) (hC.gap l a ha hl)

theorem CellsAt.hgtLaw (hC : CellsAt Q GgL GyL gc hc κ n) (k : Fin (K + 1)) (a : ℕ)
    (ha : a ≤ Q.R.w) (hk : k.val + a = Q.R.w + n) :
    (GyL k).heightClassLaw (hc k) = (Q.R.Gy (Q.R.yIdx a ha)).heightClassLaw (κ.1 (Q.R.yIdx a ha)) :=
  heightClassLaw_eq_of_heightSet_eq ((hC.yh k).trans (Q.R.hy _).symm) (hC.hgt k a ha hk)

/-! ## Condition (E) on a box -/

/-- **The edge bound on a box** (condition (E) through `IsCellEdgeBound`): the expected length of
an edge `{i, j}` of present vertices at the arrival of the vertex `w + n` is at most its cost. -/
theorem lintegral_edgeY_le (hcost : Q.IsCellEdgeBound) (hC : CellsAt Q GgL GyL gc hc κ n)
    (e : Edge Q.R.w) :
    ∫⁻ p, ENNReal.ofReal (euclidDist (WP_U3.stripPoint p (Q.R.w - 1 + n + 1 - e.1.1.val))
        (WP_U3.stripPoint p (Q.R.w - 1 + n + 1 - e.1.2.val))) ∂(cellMeasure GgL GyL gc hc) ≤
      ENNReal.ofReal (Q.cost e κ) := by
  have hw := Q.R.w_pos
  have hKn := hC.le
  have : ∀ l, IsProbabilityMeasure ((GgL l).gapClassLaw (gc l)) := fun l =>
    WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : ∀ k, IsProbabilityMeasure ((GyL k).heightClassLaw (hc k)) := fun k =>
    WP_U1.isProbabilityMeasure_heightClassLaw _ _
  have hij : e.1.1.val < e.1.2.val := e.2
  have hj : e.1.2.val ≤ Q.R.w := Nat.lt_succ_iff.mp e.1.2.isLt
  set t := Q.R.w - 1 + n with ht
  have hvK : t + 1 - e.1.1.val < K + 1 := by omega
  have huK : t + 1 - e.1.2.val < K + 1 := by omega
  have hvu : (⟨t + 1 - e.1.1.val, hvK⟩ : Fin (K + 1)) ≠ ⟨t + 1 - e.1.2.val, huK⟩ := by
    intro h
    have := congrArg Fin.val h
    dsimp only at this
    omega
  let emb : Fin (e.1.2.val - e.1.1.val) ↪ Fin K :=
    ⟨fun l => ⟨t - e.1.1.val - l.val, by omega⟩, by
      intro l l' h
      have h' := congrArg Fin.val h
      dsimp only at h'
      exact Fin.ext (by have := l.isLt; have := l'.isLt; omega)⟩
  have hemb : ∀ l, (emb l).val = t - e.1.1.val - l.val := fun l => rfl
  have hmpE := BHHBounds.Upper.measurePreserving_pi_emb (fun l => (GgL l).gapClassLaw (gc l)) emb
  have hmpY := WP_U3.measurePreserving_pair (fun k => (GyL k).heightClassLaw (hc k)) hvu
  have hlawG : (Measure.pi fun l : Fin (e.1.2.val - e.1.1.val) =>
      (GgL (emb l)).gapClassLaw (gc (emb l))) =
      Measure.pi fun l : Fin (e.1.2.val - e.1.1.val) =>
        (Q.R.Gg (Q.R.gIdx (e.1.1.val + l) (by have := l.isLt; omega))).gapClassLaw
          (κ.2 (Q.R.gIdx (e.1.1.val + l) (by have := l.isLt; omega))) :=
    congrArg Measure.pi (funext fun l => hC.gapLaw (emb l) _ _ (by rw [hemb]; have := l.isLt; omega))
  have hlaw1 := hC.hgtLaw ⟨t + 1 - e.1.1.val, hvK⟩ e.1.1.val (by omega) (by dsimp only; omega)
  have hlaw2 := hC.hgtLaw ⟨t + 1 - e.1.2.val, huK⟩ e.1.2.val hj (by dsimp only; omega)
  have hmp := hmpE.prod hmpY
  rw [hlawG, hlaw1, hlaw2] at hmp
  let F : (Fin (e.1.2.val - e.1.1.val) → ℝ) × (ℝ × ℝ) → ℝ :=
    fun x => Real.sqrt ((∑ l, x.1 l) ^ 2 + (x.2.1 - x.2.2) ^ 2)
  have hpt : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
      euclidDist (WP_U3.stripPoint p (t + 1 - e.1.1.val)) (WP_U3.stripPoint p (t + 1 - e.1.2.val)) =
        F (Prod.map (fun x : Fin K → ℝ => fun l => x (emb l))
          (fun y : Fin (K + 1) → ℝ => (y ⟨t + 1 - e.1.1.val, hvK⟩, y ⟨t + 1 - e.1.2.val, huK⟩))
          p) := by
    intro p
    have hA : (WP_U3.stripPoint p (t + 1 - e.1.1.val)).1 -
        (WP_U3.stripPoint p (t + 1 - e.1.2.val)).1 = ∑ l, p.1 (emb l) := by
      have h := WP_U3.sum_range_sub_extR p.1 (u := t + 1 - e.1.2.val) (v := t + 1 - e.1.1.val)
        (k := e.1.2.val - e.1.1.val) (by omega) (by omega)
      simp only [WP_U3.stripPoint]
      rw [h]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hidx : (⟨t + 1 - e.1.1.val - 1 - l.val, by omega⟩ : Fin K) = emb l := by
        apply Fin.ext
        rw [hemb]
        dsimp only
        omega
      rw [hidx]
    have hB : (WP_U3.stripPoint p (t + 1 - e.1.1.val)).2 -
        (WP_U3.stripPoint p (t + 1 - e.1.2.val)).2 =
        p.2 ⟨t + 1 - e.1.1.val, hvK⟩ - p.2 ⟨t + 1 - e.1.2.val, huK⟩ := by
      simp only [WP_U3.stripPoint]
      rw [WP_U3.extR_of_lt p.2 hvK, WP_U3.extR_of_lt p.2 huK]
    simp only [F, Prod.map, BHHBounds.euclidDist, BHHBounds.sqDist]
    rw [hA, hB]
  have hmeasF : Measurable fun x => ENNReal.ofReal (F x) := by
    simp only [F]
    fun_prop
  calc ∫⁻ p, ENNReal.ofReal (euclidDist (WP_U3.stripPoint p (t + 1 - e.1.1.val))
          (WP_U3.stripPoint p (t + 1 - e.1.2.val))) ∂(cellMeasure GgL GyL gc hc)
      = ∫⁻ p, ENNReal.ofReal (F (Prod.map (fun x : Fin K → ℝ => fun l => x (emb l))
          (fun y : Fin (K + 1) → ℝ => (y ⟨t + 1 - e.1.1.val, hvK⟩, y ⟨t + 1 - e.1.2.val, huK⟩))
          p)) ∂(cellMeasure GgL GyL gc hc) := by simp_rw [hpt]
    _ = ∫⁻ x, ENNReal.ofReal (F x) ∂((Measure.pi fun l : Fin (e.1.2.val - e.1.1.val) =>
          (Q.R.Gg (Q.R.gIdx (e.1.1.val + l) (by have := l.isLt; omega))).gapClassLaw
            (κ.2 (Q.R.gIdx (e.1.1.val + l) (by have := l.isLt; omega)))).prod
          (((Q.R.Gy (Q.R.yIdx e.1.1.val (by omega))).heightClassLaw
              (κ.1 (Q.R.yIdx e.1.1.val (by omega)))).prod
            ((Q.R.Gy (Q.R.yIdx e.1.2.val hj)).heightClassLaw (κ.1 (Q.R.yIdx e.1.2.val hj))))) :=
        hmp.lintegral_comp hmeasF
    _ ≤ ENNReal.ofReal (Q.cost e κ) := hcost e κ

/-- **The edges of a choice on a box**: their expected length is at most `c̄(κ, σ)`. -/
theorem lintegral_choiceLenY_le (hcost : Q.IsCellEdgeBound) (hC : CellsAt Q GgL GyL gc hc κ n)
    (ch : List (Edge Q.R.w)) :
    ∫⁻ p, ENNReal.ofReal (WP_U3.choiceLen (WP_U3.stripPoint p) (Q.R.w - 1 + n) ch)
        ∂(cellMeasure GgL GyL gc hc) ≤ ENNReal.ofReal (Q.choiceCostY κ ch) := by
  induction ch with
  | nil => simp [WP_U3.choiceLen, RevProblem.choiceCostY]
  | cons e ch ih =>
    have h1 : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
        WP_U3.choiceLen (WP_U3.stripPoint p) (Q.R.w - 1 + n) (e :: ch) =
          euclidDist (WP_U3.stripPoint p (Q.R.w - 1 + n + 1 - e.1.1.val))
            (WP_U3.stripPoint p (Q.R.w - 1 + n + 1 - e.1.2.val)) +
          WP_U3.choiceLen (WP_U3.stripPoint p) (Q.R.w - 1 + n) ch := fun p => by
      simp [WP_U3.choiceLen]
    have h2 : Q.choiceCostY κ (e :: ch) = Q.cost e κ + Q.choiceCostY κ ch := by
      simp [RevProblem.choiceCostY]
    simp_rw [h1, ENNReal.ofReal_add (BHHBounds.euclidDist_nonneg _ _)
      (WP_U3.choiceLen_nonneg _ _ _)]
    rw [lintegral_add_left ((WP_U3.continuous_dist_stripPoint _ _).measurable.ennreal_ofReal), h2,
      ENNReal.ofReal_add (Q.cost_nonneg hcost e κ) (Q.choiceCostY_nonneg hcost κ ch)]
    exact add_le_add (lintegral_edgeY_le hcost hC e) ih

/-! ## Jensen's inequality for the doubled edge -/

/-- **Jensen's inequality for the doubled edge on a box** (as phase 1's `lintegral_sqrt_class_le`):
the gaps of the first `P` pieces of the designated vertex `u = w + n - d` and its height have the
cell laws of `κ`. -/
theorem lintegral_sqrt_spurY (hC : CellsAt Q GgL GyL gc hc κ n) {P : ℕ} (hP : P < Q.P.d)
    (x c : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, p.1 ⟨Q.R.w + n - Q.P.d + i.val, by
        have := hC.le; have := Q.P.d_le; have := i.isLt; omega⟩ + x) ^ 2 +
        (p.2 ⟨Q.R.w + n - Q.P.d, by have := hC.le; omega⟩ + c) ^ 2))
      ∂(cellMeasure GgL GyL gc hc) ≤
    ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, Q.R.gMean κ (Q.P.d - 1 - i.val)
        (by have := Q.P.d_le; have := i.isLt; omega) + x) ^ 2 +
      ∑ i : Fin P, Q.R.gVar κ (Q.P.d - 1 - i.val) (by have := Q.P.d_le; have := i.isLt; omega) +
      ((Q.R.Gy (Q.R.yIdx Q.P.d Q.P.d_le)).hMid (κ.1 (Q.R.yIdx Q.P.d Q.P.d_le)) + c) ^ 2 +
      (Q.R.Gy (Q.R.yIdx Q.P.d Q.P.d_le)).hClassVar (κ.1 (Q.R.yIdx Q.P.d Q.P.d_le)))) := by
  have hd := Q.P.d_le
  have hKn := hC.le
  have : ∀ l, IsProbabilityMeasure ((GgL l).gapClassLaw (gc l)) := fun l =>
    WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : ∀ k, IsProbabilityMeasure ((GyL k).heightClassLaw (hc k)) := fun k =>
    WP_U1.isProbabilityMeasure_heightClassLaw _ _
  set Gd := Q.R.Gy (Q.R.yIdx Q.P.d Q.P.d_le) with hGd
  set yd := κ.1 (Q.R.yIdx Q.P.d Q.P.d_le) with hyd
  have : ∀ i : Fin P, IsProbabilityMeasure ((Q.R.Gg (Q.R.gIdx (Q.P.d - 1 - i.val)
      (by have := i.isLt; omega))).gapClassLaw (κ.2 (Q.R.gIdx (Q.P.d - 1 - i.val)
        (by have := i.isLt; omega)))) := fun i => WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have : IsProbabilityMeasure (Gd.heightClassLaw yd) := WP_U1.isProbabilityMeasure_heightClassLaw _ _
  let emb : Fin P ↪ Fin K := ⟨fun i => ⟨Q.R.w + n - Q.P.d + i.val, by have := i.isLt; omega⟩, by
    intro i i' h
    have h' := congrArg Fin.val h
    dsimp only at h'
    exact Fin.ext (by omega)⟩
  have hembv : ∀ i, (emb i).val = Q.R.w + n - Q.P.d + i.val := fun i => rfl
  have hmpE := BHHBounds.Upper.measurePreserving_pi_emb (fun l => (GgL l).gapClassLaw (gc l)) emb
  have hmpY := measurePreserving_eval (fun k => (GyL k).heightClassLaw (hc k))
    (⟨Q.R.w + n - Q.P.d, by omega⟩ : Fin (K + 1))
  have hlawG : (Measure.pi fun i : Fin P => (GgL (emb i)).gapClassLaw (gc (emb i))) =
      Measure.pi fun i : Fin P => (Q.R.Gg (Q.R.gIdx (Q.P.d - 1 - i.val)
        (by have := i.isLt; omega))).gapClassLaw (κ.2 (Q.R.gIdx (Q.P.d - 1 - i.val)
          (by have := i.isLt; omega))) :=
    congrArg Measure.pi (funext fun i =>
      hC.gapLaw (emb i) _ _ (by rw [hembv]; have := i.isLt; have := Q.P.d_pos; omega))
  have hlawY := hC.hgtLaw ⟨Q.R.w + n - Q.P.d, by omega⟩ Q.P.d Q.P.d_le (by dsimp only; omega)
  have hmp := hmpE.prod hmpY
  rw [hlawG, hlawY] at hmp
  have hF : Measurable fun z : (Fin P → ℝ) × ℝ =>
      ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l + x) ^ 2 + (z.2 + c) ^ 2)) := by
    fun_prop
  have h1 := hmp.lintegral_comp hF
  obtain ⟨hP1, hL2, hmean, hvar⟩ := WP_U1.cond_Ico_moments
    (Gd.t_strictMono (Fin.castSucc_lt_succ (i := yd)))
  have hcond := WP_U1.heightClassLaw_eq_cond Gd yd
  have hset : Gd.heightSet yd = Ico (Gd.t yd.castSucc) (Gd.t yd.succ) := rfl
  rw [hset] at hcond
  have hvpos : 0 < Gd.hClassVar yd := by
    unfold StripGrid.hClassVar
    have := Gd.t_strictMono (Fin.castSucc_lt_succ (i := yd))
    have : 0 < Gd.t yd.succ - Gd.t yd.castSucc := by linarith
    positivity
  have hvν : ∀ i : Fin P, 0 ≤ Q.R.gVar κ (Q.P.d - 1 - i.val) (by have := i.isLt; omega) :=
    fun i => integral_nonneg fun t => sq_nonneg _
  calc _ = ∫⁻ z, ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l + x) ^ 2 + (z.2 + c) ^ 2))
        ∂((Measure.pi fun i : Fin P => (Q.R.Gg (Q.R.gIdx (Q.P.d - 1 - i.val)
          (by have := i.isLt; omega))).gapClassLaw (κ.2 (Q.R.gIdx (Q.P.d - 1 - i.val)
            (by have := i.isLt; omega)))).prod (Gd.heightClassLaw yd)) := h1
    _ ≤ _ := by
      refine WP_U6a.lintegral_sqrt_spur_le (fun i : Fin P => (Q.R.Gg (Q.R.gIdx (Q.P.d - 1 - i.val)
          (by have := i.isLt; omega))).gapClassLaw (κ.2 (Q.R.gIdx (Q.P.d - 1 - i.val)
            (by have := i.isLt; omega)))) (Gd.heightClassLaw yd)
        (fun i => WP_U1.memLp_id_cond_gapLaw _ (WP_U1.gapLaw_gapSet_ne_zero _ _))
        (by rw [hcond]; exact hL2)
        (fun i => Q.R.gMean κ (Q.P.d - 1 - i.val) (by have := i.isLt; omega))
        (fun i => Q.R.gVar κ (Q.P.d - 1 - i.val) (by have := i.isLt; omega)) _ _ x c
        (fun i => rfl) (fun i => ?_) ?_ ?_ ?_
      · rw [variance_eq_integral measurable_id.aemeasurable]
        rfl
      · rw [hcond, hmean]
        rfl
      · rw [hcond, hvar]
        rfl
      · have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hvν i
        positivity

/-! ## The doubled edge to the target read in the families -/

theorem dirY_ne_zero_of_rowY {κ : Q.R.DConf} {δ : ℤ} {e : ℕ} (hr : Q.P.rowY κ = some (δ, e)) :
    δ = -1 ∨ δ = 1 := by
  obtain ⟨h0, rfl, -⟩ := (rowY_some_iff Q κ).mp hr
  rcases dirY_cases Q κ with ⟨h1, -⟩ | ⟨h1, -⟩ | h1
  · exact Or.inl h1
  · exact Or.inr h1
  · exact absurd h1 h0

/-- **The doubled edge of a spur on a box** (copy of phase 1's `lintegral_spurEdge_le`): the
doubled edge from the designated vertex `u` of the step `n` to its target read in the families has
expected length at most `θ_J` for the spur class `J ≤ N_θ` read in the families. -/
theorem lintegral_spurEdgeY_le (κs : ℕ → Q.R.DConf) (hC : CellsAt Q GgL GyL gc hc (κs n) n)
    {δ : ℤ} {e : ℕ} (hr : Q.P.rowY (κs n) = some (δ, e)) {K' : ℕ} (k : Fin K' → ℕ)
    (y : (v : Fin K') → Fin (k v) → Pt) (hJ : decJY Q (κs n) k y (uOf Q n) ≤ Q.P.Nθ) :
    ∫⁻ p, ENNReal.ofReal (2 * euclidDist (WP_U3.stripPoint p (uOf Q n))
        (combZY Q (upY δ) (decSideY Q κs (WP_U3.stripPoint p) k y)
          (decSideY Q κs (WP_U3.stripPoint p) k y) n)) ∂(cellMeasure GgL GyL gc hc) ≤
      ENNReal.ofReal (Q.P.θ (decJY Q (κs n) k y (uOf Q n))) := by
  have hd := Q.P.d_le
  have hd1 := Q.P.d_pos
  have hEd := Q.P.E_lt
  have hKn := hC.le
  set κ := κs n with hκ
  set u := uOf Q n with hu
  have hu' : u = Q.R.w + n - Q.P.d := rfl
  have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQualY Q κ k y u j p).Nonempty := by
    by_contra hno
    have : decJY Q κ k y u = Q.P.Nθ + 1 := natFindD_of_not hno
    omega
  have hspec : (1 ≤ decJY Q κ k y u ∧ decJY Q κ k y u ≤ Q.P.Nθ) ∧
      ∃ p, (relQualY Q κ k y u (decJY Q κ k y u) p).Nonempty := natFindD_spec hex
  have hPne : (relQualY Q κ k y u (decJY Q κ k y u) (decPY Q κ k y u)).Nonempty :=
    natFindD_spec hspec.2
  obtain ⟨J, hJdef⟩ : ∃ J, J = decJY Q κ k y u := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = decPY Q κ k y u := ⟨_, rfl⟩
  obtain ⟨z0, hz0def⟩ : ∃ z0, z0 = lexMin (relQualY Q κ k y u J P) := ⟨_, rfl⟩
  have hz0 : z0 ∈ relQualY Q κ k y u J P := by
    rw [hz0def, hJdef, hPdef]
    exact (lexLeast_lexMin ((winPts_finite k y _).subset Set.inter_subset_left) hPne).1
  have hcs := hz0.2
  unfold csetY at hcs
  rw [hr] at hcs
  obtain ⟨hPe, hp, hmem⟩ := hcs
  have huP : u + P ≤ K := by
    have : min e Q.P.E ≤ Q.P.E := min_le_right _ _
    omega
  have hZ : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
      (decSideY Q κs (WP_U3.stripPoint p) k y).z n =
        ((WP_U3.stripPoint p (u + P)).1 + z0.1, z0.2) := fun p => by
    rw [hz0def, hJdef, hPdef]
    rfl
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = if upY δ then -(Q.R.h + z0.2) else Q.R.h - z0.2 :=
    ⟨_, rfl⟩
  have hd' : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
      euclidDist (WP_U3.stripPoint p u) (combZY Q (upY δ)
        (decSideY Q κs (WP_U3.stripPoint p) k y) (decSideY Q κs (WP_U3.stripPoint p) k y) n) =
      Real.sqrt ((∑ i : Fin P, p.1 ⟨u + i.val, by have := i.isLt; omega⟩ + z0.1) ^ 2 +
        (p.2 ⟨u, by omega⟩ + cc) ^ 2) := fun p => by
    unfold combZY
    rw [hZ p]
    unfold BHHBounds.euclidDist BHHBounds.sqDist
    rw [WP_U6c.stripPoint_fst_add p huP, WP_U6c.stripPoint_snd p (by omega), hcc]
    have hh : Q.toP1.G.h = Q.R.h := rfl
    rw [hh]
    congr 1
    cases upY δ
    · simp only [Bool.false_eq_true, ite_false]
      ring
    · simp only [ite_true]
      ring
  set Gd := Q.R.Gy (Q.R.yIdx Q.P.d Q.P.d_le) with hGd
  set yd := κ.1 (Q.R.yIdx Q.P.d Q.P.d_le) with hyd
  have hside : (Gd.hMid yd + cc) ^ 2 =
      ((if δ = -1 then Gd.hMid yd else Q.R.h - Gd.hMid yd) + lamOf Q.toP1.G (upY δ) z0.2) ^ 2 := by
    rw [hcc]
    have hh : Q.toP1.G.h = Q.R.h := rfl
    rcases dirY_ne_zero_of_rowY hr with rfl | rfl
    · have hup : upY (-1) = false := by decide
      simp only [hup, Bool.false_eq_true, ite_false, ite_true, lamOf, hh]
    · have hup : upY 1 = true := by decide
      have h1 : ¬((1 : ℤ) = -1) := by norm_num
      simp only [hup, ite_true, h1, ite_false, lamOf]
      ring
  have hmeas : Measurable fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
      ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, p.1 ⟨u + i.val, by have := i.isLt; omega⟩ +
        z0.1) ^ 2 + (p.2 ⟨u, by omega⟩ + cc) ^ 2)) := by
    fun_prop
  have hPd : P < Q.P.d := hp
  have hθ : 2 * Real.sqrt ((∑ i : Fin P, Q.R.gMean κ (Q.P.d - 1 - i.val)
        (by have := i.isLt; omega) + z0.1) ^ 2 +
      ∑ i : Fin P, Q.R.gVar κ (Q.P.d - 1 - i.val) (by have := i.isLt; omega) +
      ((if δ = -1 then Gd.hMid yd else Q.R.h - Gd.hMid yd) + lamOf Q.toP1.G (upY δ) z0.2) ^ 2 +
      Gd.hClassVar yd) ≤ Q.P.θ J := hmem.2.2
  calc _ = ∫⁻ p, ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt ((∑ i : Fin P,
          p.1 ⟨u + i.val, by have := i.isLt; omega⟩ + z0.1) ^ 2 + (p.2 ⟨u, by omega⟩ + cc) ^ 2))
          ∂(cellMeasure GgL GyL gc hc) := by
        refine lintegral_congr fun p => ?_
        rw [hd' p, ENNReal.ofReal_mul zero_le_two]
    _ = ENNReal.ofReal 2 * ∫⁻ p, ENNReal.ofReal (Real.sqrt ((∑ i : Fin P,
          p.1 ⟨u + i.val, by have := i.isLt; omega⟩ + z0.1) ^ 2 + (p.2 ⟨u, by omega⟩ + cc) ^ 2))
          ∂(cellMeasure GgL GyL gc hc) := lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, Q.R.gMean κ (Q.P.d - 1 - i.val)
          (by have := i.isLt; omega) + z0.1) ^ 2 +
        ∑ i : Fin P, Q.R.gVar κ (Q.P.d - 1 - i.val) (by have := i.isLt; omega) +
        (Gd.hMid yd + cc) ^ 2 + Gd.hClassVar yd)) := by
        gcongr
        exact lintegral_sqrt_spurY hC hPd z0.1 cc
    _ = ENNReal.ofReal (2 * Real.sqrt ((∑ i : Fin P, Q.R.gMean κ (Q.P.d - 1 - i.val)
          (by have := i.isLt; omega) + z0.1) ^ 2 +
        ∑ i : Fin P, Q.R.gVar κ (Q.P.d - 1 - i.val) (by have := i.isLt; omega) +
        ((if δ = -1 then Gd.hMid yd else Q.R.h - Gd.hMid yd) + lamOf Q.toP1.G (upY δ) z0.2) ^ 2 +
        Gd.hClassVar yd)) := by
        rw [← ENNReal.ofReal_mul zero_le_two, hside]
    _ ≤ _ := by
        rw [← hJdef]
        exact ENNReal.ofReal_le_ofReal hθ

/-! ## The cost of one step -/

variable (Q) (V : Q.State → ℝ)

theorem runEstY_nonneg (hcost : Q.IsCellEdgeBound) (c0 : Q.R.Config) (κs : ℕ → Q.R.DConf)
    (Js : ℕ → ℕ) (n : ℕ) : 0 ≤ runEstY Q V c0 κs Js n := by
  unfold runEstY estY
  refine add_nonneg (Q.choiceCostY_nonneg hcost _ _) ?_
  split_ifs with hs
  · obtain ⟨f', hf'⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨-, -, h1, h2, -⟩ := spurNowY_some Q V hf'
    exact (Q.P.θ_pos_of_mem h1 h2).le
  · exact le_rfl

/-- **The expected cost of a step on a box** (Step 2 of the proof of Proposition Y1.11): for given
families of the windows of both neighbours, at most the cost bound `c̄(κ, σ)` without a spur, and
`θ_J + c̄(κ, σ')` with a spur. -/
theorem lintegral_lenGenY_step_le (hcost : Q.IsCellEdgeBound) (c0 : Q.R.Config)
    (κs : ℕ → Q.R.DConf) (hC : CellsAt Q GgL GyL gc hc (κs n) n) {K' : ℕ}
    (km : Fin K' → ℕ) (ym : (v : Fin K') → Fin (km v) → Pt)
    (kp : Fin K' → ℕ) (yp : (v : Fin K') → Fin (kp v) → Pt) :
    ∫⁻ p, ENNReal.ofReal (lenGenY Q V c0 κs (WP_U3.stripPoint p)
        (decSideY Q κs (WP_U3.stripPoint p) km ym) (decSideY Q κs (WP_U3.stripPoint p) kp yp) n)
      ∂(cellMeasure GgL GyL gc hc) ≤
    ENNReal.ofReal (runEstY Q V c0 κs (jsDecY Q κs km ym kp yp) n) := by
  have hw := Q.R.w_pos
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = jsDecY Q κs km ym kp yp := ⟨_, rfl⟩
  rw [← hJs]
  have hL : ∀ p : (Fin K → ℝ) × (Fin (K + 1) → ℝ),
      lenGenY Q V c0 κs (WP_U3.stripPoint p) (decSideY Q κs (WP_U3.stripPoint p) km ym)
        (decSideY Q κs (WP_U3.stripPoint p) kp yp) n =
      WP_U3.choiceLen (WP_U3.stripPoint p) (Q.R.w - 1 + n) (runChoiceY Q V c0 κs Js n).1 +
        if (runSpurY Q V c0 κs Js n).isSome then
          2 * euclidDist (WP_U3.stripPoint p (uOf Q n)) (combZY Q (upAtY Q (κs n))
            (decSideY Q κs (WP_U3.stripPoint p) km ym) (decSideY Q κs (WP_U3.stripPoint p) kp yp) n)
        else 0 := fun p => by
    rw [hJs]
    rfl
  have hmA : ∀ ch : List (Edge Q.R.w), Measurable fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) =>
      ENNReal.ofReal (WP_U3.choiceLen (WP_U3.stripPoint p) (Q.R.w - 1 + n) ch) := fun ch =>
    (WP_U3.continuous_choiceLen _ ch).measurable.ennreal_ofReal
  have hch := lintegral_choiceLenY_le hcost hC (runChoiceY Q V c0 κs Js n).1
  have hE : runEstY Q V c0 κs Js n = Q.choiceCostY (κs n) (runChoiceY Q V c0 κs Js n).1 +
      if (runSpurY Q V c0 κs Js n).isSome then Q.P.θ (Js n) else 0 := rfl
  simp_rw [hL]
  rw [hE]
  rcases hsp : runSpurY Q V c0 κs Js n with _ | f'
  · simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
    exact hch
  · obtain ⟨-, ⟨⟨δ, e⟩, hr⟩, hJ1, hJN, -⟩ := spurNowY_some Q V hsp
    have hupAt : upAtY Q (κs n) = upY δ := by
      unfold upAtY
      rw [hr]
    simp only [Option.isSome_some, ite_true]
    have hB : ∫⁻ p, ENNReal.ofReal (2 * euclidDist (WP_U3.stripPoint p (uOf Q n))
        (combZY Q (upAtY Q (κs n)) (decSideY Q κs (WP_U3.stripPoint p) km ym)
          (decSideY Q κs (WP_U3.stripPoint p) kp yp) n)) ∂(cellMeasure GgL GyL gc hc) ≤
        ENNReal.ofReal (Q.P.θ (Js n)) := by
      rw [hupAt]
      have hJu : Js n = if upY δ then decJY Q (κs n) kp yp (uOf Q n)
          else decJY Q (κs n) km ym (uOf Q n) := by
        rw [hJs, ← hupAt]
        rfl
      rcases hup : upY δ
      · rw [hup] at hJu
        simp only [Bool.false_eq_true, ite_false] at hJu
        rw [hJu] at hJN ⊢
        have h := lintegral_spurEdgeY_le κs hC hr km ym hJN
        rw [hup] at h
        exact h
      · rw [hup] at hJu
        simp only [ite_true] at hJu
        rw [hJu] at hJN ⊢
        have h := lintegral_spurEdgeY_le κs hC hr kp yp hJN
        rw [hup] at h
        exact h
    have hθ := Q.P.θ_pos_of_mem hJ1 hJN
    simp_rw [ENNReal.ofReal_add (WP_U3.choiceLen_nonneg _ _ _)
      (mul_nonneg zero_le_two (BHHBounds.euclidDist_nonneg _ _))]
    rw [lintegral_add_left (hmA _), ENNReal.ofReal_add (Q.choiceCostY_nonneg hcost _ _) hθ.le]
    exact add_le_add hch hB

end Y1

end

end TSPConstant3
