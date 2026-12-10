/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Upper.Spur.StripSpur.Chain
import TSPConstant.Upper.Spur.Class.Jensen

/-!
# The expected cost of a step given the classes and the families

Owned by WP-U6c, helper of `Upper/Spur/StripSpur` (Step 2 of the proof of Proposition 9.16
`ub:prop:spurstrip`). Given the classes `(gc, hc)` of the strip and the families of points of the
windows of the two neighbours, the expected cost of the step `n` under the law of the strip given
the classes is at most the cost bound `spurCost` of the rule with spurs:

* `lintegral_sqrt_class_le`: Jensen's inequality for the doubled edge, through the class laws
  (Lemma 9.13(b));
* `lintegral_spurEdge_le`: the doubled edge to the target read in the families costs at most
  `θ_J` for the spur class `J` (the target qualifies at the level `J`);
* `lintegral_lenGen_dec_le`: the sum over the first `m` steps (Step 2, with the edges of the
  choices bounded by `WP_U3.lintegral_choiceLen_le`).
-/

open MeasureTheory ProbabilityTheory Set Finset
open scoped ENNReal

namespace TSPConstant.WP_U6c

open BHHBounds (Pt euclidDist)

noncomputable section

/-! ## Jensen's inequality through the class laws -/

/-- **Jensen's inequality for the doubled edge** (Lemma 9.13(b)): under the law of the strip given
the classes, the expected value of `√((∑_{i < P} g_{u+i} + x)² + (y_u + c)²)` is at most
`√((∑ μ + x)² + ∑ σ² + (hMid + c)² + τ²)` with the class means and variances. -/
theorem lintegral_sqrt_class_le (G : StripGrid) {K : ℕ} (gc : Fin K → Fin G.Ng)
    (hc : Fin (K + 1) → Fin G.Ny) {u P : ℕ} (huP : u + P ≤ K) (x c : ℝ) :
    ∫⁻ p, ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, p.1 ⟨u + i.val, by have := i.isLt; omega⟩ +
        x) ^ 2 + (p.2 ⟨u, by omega⟩ + c) ^ 2)) ∂(WP_U3.binMeasure G gc hc) ≤
      ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, G.classMean (gc ⟨u + i.val,
          by have := i.isLt; omega⟩) + x) ^ 2 +
        ∑ i : Fin P, G.classVar (gc ⟨u + i.val, by have := i.isLt; omega⟩) +
        (G.hMid (hc ⟨u, by omega⟩) + c) ^ 2 + G.hClassVar (hc ⟨u, by omega⟩))) := by
  have := WP_U1.isProbabilityMeasure_gapClassLaw G
  have := WP_U1.isProbabilityMeasure_heightClassLaw G
  let emb : Fin P ↪ Fin K := ⟨fun i => ⟨u + i.val, by have := i.isLt; omega⟩, by
    intro i i' h
    have h' := congrArg Fin.val h
    exact Fin.ext (by simpa using h')⟩
  have hmpE := BHHBounds.Upper.measurePreserving_pi_emb (fun l => G.gapClassLaw (gc l)) emb
  have hmpY := measurePreserving_eval (fun k => G.heightClassLaw (hc k))
    (⟨u, by omega⟩ : Fin (K + 1))
  have hmp := hmpE.prod hmpY
  have hF : Measurable fun z : (Fin P → ℝ) × ℝ =>
      ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l + x) ^ 2 + (z.2 + c) ^ 2)) := by
    fun_prop
  have h1 := hmp.lintegral_comp hF
  have hb := WP_U1.heightClass_width_pos G (hc ⟨u, by omega⟩)
  obtain ⟨hP1, hL2, hmean, hvar⟩ := WP_U1.cond_Ico_moments
    (G.t_strictMono (Fin.castSucc_lt_succ (i := hc ⟨u, by omega⟩)))
  have hcond := WP_U1.heightClassLaw_eq_cond G (hc ⟨u, by omega⟩)
  have hset : G.heightSet (hc ⟨u, by omega⟩) =
      Ico (G.t (hc ⟨u, by omega⟩).castSucc) (G.t (hc ⟨u, by omega⟩).succ) := rfl
  rw [hset] at hcond
  have hvpos : 0 < G.hClassVar (hc ⟨u, by omega⟩) := by
    unfold StripGrid.hClassVar
    positivity
  have hvν : ∀ l : Fin P, 0 ≤ G.classVar (gc (emb l)) := fun l =>
    integral_nonneg fun t => sq_nonneg _
  calc _ = ∫⁻ z, ENNReal.ofReal (Real.sqrt ((∑ l, z.1 l + x) ^ 2 + (z.2 + c) ^ 2))
        ∂((Measure.pi fun l => G.gapClassLaw (gc (emb l))).prod
          (G.heightClassLaw (hc ⟨u, by omega⟩))) := h1
    _ ≤ _ := by
      refine WP_U6a.lintegral_sqrt_spur_le (fun l => G.gapClassLaw (gc (emb l)))
        (G.heightClassLaw (hc ⟨u, by omega⟩))
        (fun l => WP_U1.memLp_id_cond_gapLaw G (WP_U1.gapLaw_gapSet_ne_zero G _))
        (by rw [hcond]; exact hL2) (fun l => G.classMean (gc (emb l)))
        (fun l => G.classVar (gc (emb l))) _ _ x c (fun l => rfl) (fun l => ?_) ?_ ?_ ?_
      · rw [variance_eq_integral measurable_id.aemeasurable]
        rfl
      · rw [hcond, hmean]
        rfl
      · rw [hcond, hvar]
        rfl
      · have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hvν l
        positivity

theorem stripPoint_fst_add {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) {u P : ℕ}
    (h : u + P ≤ K) : (WP_U3.stripPoint p (u + P)).1 =
      (WP_U3.stripPoint p u).1 + ∑ i : Fin P, p.1 ⟨u + i.val, by have := i.isLt; omega⟩ := by
  simp only [WP_U3.stripPoint]
  rw [Finset.sum_range_add]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun x => WP_U3.extR p.1 (u + x))]
  exact Finset.sum_congr rfl fun i _ => WP_U3.extR_of_lt p.1 _

theorem stripPoint_snd {K : ℕ} (p : (Fin K → ℝ) × (Fin (K + 1) → ℝ)) {u : ℕ} (h : u < K + 1) :
    (WP_U3.stripPoint p u).2 = p.2 ⟨u, h⟩ :=
  WP_U3.extR_of_lt p.2 h

/-! ## The doubled edge to the target read in the families -/

variable (Q : SpurProblem)

/-- **The doubled edge of a spur** (Lemma 9.13(b), Step 2 of the proof of Proposition 9.16):
given the classes and the families of the windows, the doubled edge from the vertex `u` with the
row `ρ` to its target read in the families (`decSide`) has expected length at most `θ_J` for the
spur class `J ≤ N_θ` read in the families: the target lies in a piece of `u` with bound cost
`ψ ≤ θ_J`, and `ψ` bounds twice the expected length by Jensen's inequality. -/
theorem lintegral_spurEdge_le {m : ℕ} (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng)
    (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny) {u : ℕ} {ρ : Row Q.G}
    (hr : rowAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) u = some ρ)
    (huK : u + ρ.e < Q.w - 1 + m) (k : Fin (Q.w - 1 + m) → ℕ)
    (y : (v : Fin (Q.w - 1 + m)) → Fin (k v) → Pt)
    (hJ : decJ Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) k y u ≤ Q.P.Nθ) :
    ∫⁻ p, ENNReal.ofReal (2 * euclidDist (WP_U3.stripPoint p u)
        (combZ Q.G (upOf Q ρ)
          (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) k y)
          (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) k y)
          u)) ∂(WP_U3.binMeasure Q.G gc hc) ≤
      ENNReal.ofReal
        (Q.P.θ (decJ Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) k y u)) := by
  obtain ⟨gs, hgs⟩ : ∃ f, f = WP_U3.ext Q.G.Ng_pos gc := ⟨_, rfl⟩
  obtain ⟨ys, hys⟩ : ∃ f, f = WP_U3.ext Q.G.Ny_pos hc := ⟨_, rfl⟩
  rw [← hgs, ← hys] at hr hJ ⊢
  obtain ⟨hb, hgaps, -, hdir0, -⟩ := rowAt_spec Q hr
  have hex : ∃ j, (1 ≤ j ∧ j ≤ Q.P.Nθ) ∧ ∃ p, (relQual Q gs ys k y u j p).Nonempty := by
    by_contra hno
    have : decJ Q gs ys k y u = Q.P.Nθ + 1 := natFindD_of_not hno
    omega
  have hspec : (1 ≤ decJ Q gs ys k y u ∧ decJ Q gs ys k y u ≤ Q.P.Nθ) ∧
      ∃ p, (relQual Q gs ys k y u (decJ Q gs ys k y u) p).Nonempty := natFindD_spec hex
  have hPne : (relQual Q gs ys k y u (decJ Q gs ys k y u) (decP Q gs ys k y u)).Nonempty :=
    natFindD_spec hspec.2
  obtain ⟨J, hJdef⟩ : ∃ J, J = decJ Q gs ys k y u := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P, P = decP Q gs ys k y u := ⟨_, rfl⟩
  obtain ⟨z0, hz0def⟩ : ∃ z0, z0 = lexMin (relQual Q gs ys k y u J P) := ⟨_, rfl⟩
  have hz0 : z0 ∈ relQual Q gs ys k y u J P := by
    rw [hz0def, hJdef, hPdef]
    exact (lexLeast_lexMin ((winPts_finite k y _).subset Set.inter_subset_left) hPne).1
  have hcs := hz0.2
  unfold cset at hcs
  rw [hr] at hcs
  obtain ⟨hp, hmem⟩ := hcs
  have hPe : P ≤ ρ.e := Nat.lt_succ_iff.mp hp
  have huP : u + P ≤ Q.w - 1 + m := by omega
  have hZ : ∀ p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ),
      (decSide Q gs ys (WP_U3.stripPoint p) k y).z u =
        ((WP_U3.stripPoint p (u + P)).1 + z0.1, z0.2) := fun p => by
    rw [hz0def, hJdef, hPdef]
    rfl
  obtain ⟨cc, hcc⟩ : ∃ cc : ℝ, cc = if upOf Q ρ then -(Q.G.h + z0.2) else Q.G.h - z0.2 :=
    ⟨_, rfl⟩
  have hd : ∀ p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ),
      euclidDist (WP_U3.stripPoint p u) (combZ Q.G (upOf Q ρ)
        (decSide Q gs ys (WP_U3.stripPoint p) k y) (decSide Q gs ys (WP_U3.stripPoint p) k y) u) =
      Real.sqrt ((∑ i : Fin P, p.1 ⟨u + i.val, by have := i.isLt; omega⟩ + z0.1) ^ 2 +
        (p.2 ⟨u, by omega⟩ + cc) ^ 2) := fun p => by
    unfold combZ
    rw [hZ p]
    unfold BHHBounds.euclidDist BHHBounds.sqDist
    rw [stripPoint_fst_add p huP, stripPoint_snd p (by omega), hcc]
    congr 1
    cases upOf Q ρ
    · simp only [Bool.false_eq_true, ite_false]
      ring
    · simp only [ite_true]
      ring
  have hgi : ∀ i : Fin P, ρ.gaps ⟨i.val, by have := i.isLt; omega⟩ =
      gc ⟨u + i.val, by have := i.isLt; omega⟩ := fun i => by
    subst hgs
    rw [hgaps ⟨i.val, by have := i.isLt; omega⟩, WP_U3.ext_of_lt]
  have hbi : ρ.b = hc ⟨u, by omega⟩ := by
    subst hys
    rw [hb, WP_U3.ext_of_lt]
  have hside : (Q.G.hMid (hc ⟨u, by omega⟩) + cc) ^ 2 =
      (Q.P.sideDist ρ.b + lamOf Q.G (upOf Q ρ) z0.2) ^ 2 := by
    rw [hcc, ← hbi]
    rcases dir_cases Q ρ.b with h | h | h
    · have hu : upOf Q ρ = false := by unfold upOf; rw [h]; rfl
      have hs : Q.P.sideDist ρ.b = Q.G.hMid ρ.b := by
        simp only [SpurParams.sideDist, h, ite_true]
      rw [hu, hs]
      unfold lamOf
      simp only [Bool.false_eq_true, ite_false]
    · exact absurd h hdir0
    · have hu : upOf Q ρ = true := by unfold upOf; rw [h]; rfl
      have hs : Q.P.sideDist ρ.b = Q.G.h - Q.G.hMid ρ.b := by
        norm_num [SpurParams.sideDist, h]
      rw [hu, hs]
      unfold lamOf
      simp only [ite_true]
      ring
  have hmeas : Measurable fun p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ) =>
      ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, p.1 ⟨u + i.val, by have := i.isLt; omega⟩ +
        z0.1) ^ 2 + (p.2 ⟨u, by omega⟩ + cc) ^ 2)) := by
    fun_prop
  calc _ = ∫⁻ p, ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt ((∑ i : Fin P,
          p.1 ⟨u + i.val, by have := i.isLt; omega⟩ + z0.1) ^ 2 + (p.2 ⟨u, by omega⟩ + cc) ^ 2))
          ∂(WP_U3.binMeasure Q.G gc hc) := by
        refine lintegral_congr fun p => ?_
        rw [hd p, ENNReal.ofReal_mul zero_le_two]
    _ = ENNReal.ofReal 2 * ∫⁻ p, ENNReal.ofReal (Real.sqrt ((∑ i : Fin P,
          p.1 ⟨u + i.val, by have := i.isLt; omega⟩ + z0.1) ^ 2 + (p.2 ⟨u, by omega⟩ + cc) ^ 2))
          ∂(WP_U3.binMeasure Q.G gc hc) := lintegral_const_mul _ hmeas
    _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (Real.sqrt ((∑ i : Fin P, Q.G.classMean (gc ⟨u + i.val,
          by have := i.isLt; omega⟩) + z0.1) ^ 2 +
        ∑ i : Fin P, Q.G.classVar (gc ⟨u + i.val, by have := i.isLt; omega⟩) +
        (Q.G.hMid (hc ⟨u, by omega⟩) + cc) ^ 2 + Q.G.hClassVar (hc ⟨u, by omega⟩))) :=
        by gcongr; exact lintegral_sqrt_class_le Q.G gc hc huP z0.1 cc
    _ = ENNReal.ofReal (psiRel Q ρ ⟨P, hp⟩ z0.1 (lamOf Q.G (upOf Q ρ) z0.2)) := by
        rw [← ENNReal.ofReal_mul zero_le_two, hside]
        unfold psiRel
        simp only [hgi, hbi]
    _ ≤ _ := by
        rw [← hJdef]
        exact ENNReal.ofReal_le_ofReal hmem.2.2

/-! ## The cost of one step -/

variable (V : Q.State → ℝ)

theorem lenStep_nonneg (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (pt : ℕ → Pt)
    (z : Pt) (n : ℕ) : 0 ≤ lenStep Q V gs ys Js pt z n := by
  unfold lenStep
  refine add_nonneg (WP_U3.choiceLen_nonneg _ _ _) ?_
  split_ifs
  · exact mul_nonneg zero_le_two (BHHBounds.euclidDist_nonneg _ _)
  · exact le_rfl

/-- The cost bound of a step of the run is nonnegative. -/
theorem spurCost_run_nonneg (hcost : IsEdgeBound Q.G Q.cost) (gs : ℕ → Fin Q.G.Ng)
    (ys : ℕ → Fin Q.G.Ny) (Js : ℕ → ℕ) (n : ℕ) :
    0 ≤ WP_U6a.spurCost Q V (runState Q V gs ys Js n) (innov Q gs ys Js n) := by
  unfold WP_U6a.spurCost
  rcases hs : WP_U6a.spurNow Q V (runState Q V gs ys Js n) (innov Q gs ys Js n) with _ | f'
  · exact WP_U3.Rule.cost_nonneg hcost _ _ _ _
  · obtain ⟨-, -, h1, h2⟩ := runSpur_some Q V (f' := f') hs
    dsimp only
    have hv : (innov Q gs ys Js n).2.2.val = Js (Q.w + n - Q.P.d) := by
      change min (Js (Q.w + n - Q.P.d)) (Q.P.Nθ + 1) = _
      omega
    rw [hv]
    exact add_nonneg (WP_U6a.θ_pos_of_mem Q.P h1 h2).le (WP_U3.Rule.cost_nonneg hcost _ _ _ _)

theorem combZ_true (G : StripGrid) (sm sp : Side) (u : ℕ) :
    combZ G true sm sp u = combZ G true sp sp u := rfl

theorem combZ_false (G : StripGrid) (sm sp : Side) (u : ℕ) :
    combZ G false sm sp u = combZ G false sm sm u := rfl

/-- **The expected cost of a step given the classes and the families** (Step 2 of the proof of
Proposition 9.16): at most the cost bound `c̄⁰` of the step without a spur, and `θ_J + c̄¹` with
a spur. -/
theorem lintegral_lenGen_step_le (hcost : IsEdgeBound Q.G Q.cost) {m : ℕ}
    (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny)
    (km : Fin (Q.w - 1 + m) → ℕ) (ym : (v : Fin (Q.w - 1 + m)) → Fin (km v) → Pt)
    (kp : Fin (Q.w - 1 + m) → ℕ) (yp : (v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt)
    {n : ℕ} (hn : n < m) :
    ∫⁻ p, ENNReal.ofReal (lenGen Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc)
        (WP_U3.stripPoint p)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) km ym)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) kp yp)
        n) ∂(WP_U3.binMeasure Q.G gc hc) ≤
      ENNReal.ofReal (WP_U6a.spurCost Q V
        (runState Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc)
          (jsDec Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) km ym kp yp) n)
        (innov Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc)
          (jsDec Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) km ym kp yp) n)) := by
  have hw := Q.w_pos
  have hd1 := Q.P.d_pos
  have hdw := Q.P.d_le
  have hEd := Q.P.E_lt
  obtain ⟨Js, hJs⟩ : ∃ Js, Js = jsDec Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc)
      km ym kp yp := ⟨_, rfl⟩
  rw [← hJs]
  obtain ⟨u, hu⟩ : ∃ u, u = Q.w + n - Q.P.d := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = Q.w - 1 + n := ⟨_, rfl⟩
  have htK : t < Q.w - 1 + m := by omega
  have hwt : Q.w ≤ t + 1 := by omega
  have hL : ∀ p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ),
      lenGen Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) km ym)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) kp yp)
        n =
      WP_U3.choiceLen (WP_U3.stripPoint p) t
          (runChoice Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n).1 +
        if (runSpur Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n).isSome then
          2 * euclidDist (WP_U3.stripPoint p u) (combZ Q.G
            (upAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) u)
            (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
              km ym)
            (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
              kp yp) u)
        else 0 := fun p => by
    rw [hJs, hu, ht]
    rfl
  have hs2 : (runState Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n).2 =
      WP_U3.timeConfig Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) t := by
    rw [runState_snd, ht]
  have hb : WP_U3.ext Q.G.Ny_pos hc (Q.w + n) = WP_U3.ext Q.G.Ny_pos hc (t + 1) := by
    rw [show Q.w + n = t + 1 by omega]
  -- the edges of a choice from a state with the configuration of the step
  have hch : ∀ st : Q.State, st.2 = (runState Q V (WP_U3.ext Q.G.Ng_pos gc)
      (WP_U3.ext Q.G.Ny_pos hc) Js n).2 →
      ∫⁻ p, ENNReal.ofReal (WP_U3.choiceLen (WP_U3.stripPoint p) t
          ((WP_U3.bestRule Q V).choice st (WP_U3.ext Q.G.Ng_pos gc (Q.w - 1 + n))
            (WP_U3.ext Q.G.Ny_pos hc (Q.w + n))).1) ∂(WP_U3.binMeasure Q.G gc hc) ≤
        ENNReal.ofReal ((WP_U3.bestRule Q V).cost st (WP_U3.ext Q.G.Ng_pos gc (Q.w - 1 + n))
          (WP_U3.ext Q.G.Ny_pos hc (Q.w + n))) := fun st hst => by
    rw [WP_U3.Rule.cost, hst, hs2, hb, ← ht]
    exact WP_U3.lintegral_choiceLen_le Q hcost gc hc htK hwt _
  have hmA : ∀ ch : List (Edge Q.w), Measurable fun p : (Fin (Q.w - 1 + m) → ℝ) ×
      (Fin (Q.w - 1 + m + 1) → ℝ) =>
      ENNReal.ofReal (WP_U3.choiceLen (WP_U3.stripPoint p) t ch) := fun ch =>
    (WP_U3.continuous_choiceLen t ch).measurable.ennreal_ofReal
  simp_rw [hL]
  rcases hsp : runSpur Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n with _ | f'
  · -- no spur
    have hsn : WP_U6a.spurNow Q V (runState Q V (WP_U3.ext Q.G.Ng_pos gc)
        (WP_U3.ext Q.G.Ny_pos hc) Js n) (innov Q (WP_U3.ext Q.G.Ng_pos gc)
          (WP_U3.ext Q.G.Ny_pos hc) Js n) = none := hsp
    have hrc : runChoice Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n =
        (WP_U3.bestRule Q V).choice (runState Q V (WP_U3.ext Q.G.Ng_pos gc)
          (WP_U3.ext Q.G.Ny_pos hc) Js n) (WP_U3.ext Q.G.Ng_pos gc (Q.w - 1 + n))
          (WP_U3.ext Q.G.Ny_pos hc (Q.w + n)) := by
      unfold runChoice
      rw [hsp]
    unfold WP_U6a.spurCost
    rw [hsn, hrc]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, add_zero]
    exact hch _ rfl
  · -- a spur
    obtain ⟨-, ⟨ρ, hr⟩, hJ1, hJN⟩ := runSpur_some Q V hsp
    rw [← hu] at hr hJ1 hJN
    have hsn : WP_U6a.spurNow Q V (runState Q V (WP_U3.ext Q.G.Ng_pos gc)
        (WP_U3.ext Q.G.Ny_pos hc) Js n) (innov Q (WP_U3.ext Q.G.Ng_pos gc)
          (WP_U3.ext Q.G.Ny_pos hc) Js n) = some f' := hsp
    have hrc : runChoice Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n =
        (WP_U3.bestRule Q V).choice (f', (runState Q V (WP_U3.ext Q.G.Ng_pos gc)
          (WP_U3.ext Q.G.Ny_pos hc) Js n).2) (WP_U3.ext Q.G.Ng_pos gc (Q.w - 1 + n))
          (WP_U3.ext Q.G.Ny_pos hc (Q.w + n)) := by
      unfold runChoice
      rw [hsp]
    have hv : (innov Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) Js n).2.2.val =
        Js u := by
      change min (Js (Q.w + n - Q.P.d)) (Q.P.Nθ + 1) = _
      rw [← hu]
      omega
    unfold WP_U6a.spurCost
    rw [hsn, hrc]
    dsimp only
    rw [hv]
    simp only [Option.isSome_some, ite_true]
    obtain ⟨-, -, hE, -, -⟩ := rowAt_spec Q hr
    have huK : u + ρ.e < Q.w - 1 + m := by omega
    have hupAt : upAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) u = upOf Q ρ := by
      unfold upAt
      rw [hr]
    -- the doubled edge
    have hB : ∫⁻ p, ENNReal.ofReal (2 * euclidDist (WP_U3.stripPoint p u) (combZ Q.G
        (upAt Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) u)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
          km ym)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
          kp yp) u)) ∂(WP_U3.binMeasure Q.G gc hc) ≤ ENNReal.ofReal (Q.P.θ (Js u)) := by
      rw [hupAt]
      have hJu : Js u = if upOf Q ρ then decJ Q (WP_U3.ext Q.G.Ng_pos gc)
          (WP_U3.ext Q.G.Ny_pos hc) kp yp u else decJ Q (WP_U3.ext Q.G.Ng_pos gc)
          (WP_U3.ext Q.G.Ny_pos hc) km ym u := by
        rw [hJs, ← hupAt]
        rfl
      rcases hup : upOf Q ρ
      · rw [hup] at hJu
        simp only [Bool.false_eq_true, ite_false] at hJu
        rw [hJu] at hJN ⊢
        have h := lintegral_spurEdge_le Q gc hc hr huK km ym hJN
        rw [hup] at h
        exact h
      · rw [hup] at hJu
        simp only [ite_true] at hJu
        rw [hJu] at hJN ⊢
        have h := lintegral_spurEdge_le Q gc hc hr huK kp yp hJN
        rw [hup] at h
        exact h
    have hθ := WP_U6a.θ_pos_of_mem Q.P hJ1 hJN
    simp_rw [ENNReal.ofReal_add (WP_U3.choiceLen_nonneg _ _ _)
      (mul_nonneg zero_le_two (BHHBounds.euclidDist_nonneg _ _))]
    rw [lintegral_add_left (hmA _), ENNReal.ofReal_add hθ.le
      (WP_U3.Rule.cost_nonneg hcost _ _ _ _), add_comm (ENNReal.ofReal (Q.P.θ (Js u)))]
    exact add_le_add (hch _ rfl) hB

theorem lenGen_nonneg (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny) (pt : ℕ → Pt) (sm sp : Side)
    (n : ℕ) : 0 ≤ lenGen Q V gs ys pt sm sp n :=
  lenStep_nonneg Q V _ _ _ _ _ _

theorem measurable_combZ_dec {K : ℕ} (gs : ℕ → Fin Q.G.Ng) (ys : ℕ → Fin Q.G.Ny)
    (km : Fin K → ℕ) (ym : (v : Fin K) → Fin (km v) → Pt) (kp : Fin K → ℕ)
    (yp : (v : Fin K) → Fin (kp v) → Pt) {Ω : Type*} [MeasurableSpace Ω] {pt : Ω → ℕ → Pt}
    (hpt : Measurable pt) (up : Bool) (u : ℕ) :
    Measurable fun ω => combZ Q.G up (decSide Q gs ys (pt ω) km ym)
      (decSide Q gs ys (pt ω) kp yp) u := by
  have hm := measurable_decZ Q gs ys km hpt (measurable_const (a := ym)) u
  have hp := measurable_decZ Q gs ys kp hpt (measurable_const (a := yp)) u
  cases up
  · change Measurable fun ω => (((decSide Q gs ys (pt ω) km ym).z u).1,
      ((decSide Q gs ys (pt ω) km ym).z u).2 - Q.G.h)
    exact hm.fst.prodMk (hm.snd.sub measurable_const)
  · change Measurable fun ω => (((decSide Q gs ys (pt ω) kp yp).z u).1,
      Q.G.h + ((decSide Q gs ys (pt ω) kp yp).z u).2)
    exact hp.fst.prodMk (measurable_const.add hp.snd)

theorem measurable_stripPoint (K : ℕ) :
    Measurable fun p : (Fin K → ℝ) × (Fin (K + 1) → ℝ) => WP_U3.stripPoint p :=
  measurable_pi_iff.mpr fun k => (WP_U3.continuous_stripPoint k).measurable

/-- **The expected cost of the first `m` steps given the classes and the families** (Step 2 of
the proof of Proposition 9.16): at most the sum of the cost bounds of the rule with spurs, with
the spur classes read in the families. -/
theorem lintegral_lenGen_dec_le (hcost : IsEdgeBound Q.G Q.cost) {m : ℕ}
    (gc : Fin (Q.w - 1 + m) → Fin Q.G.Ng) (hc : Fin (Q.w - 1 + m + 1) → Fin Q.G.Ny)
    (km : Fin (Q.w - 1 + m) → ℕ) (ym : (v : Fin (Q.w - 1 + m)) → Fin (km v) → Pt)
    (kp : Fin (Q.w - 1 + m) → ℕ) (yp : (v : Fin (Q.w - 1 + m)) → Fin (kp v) → Pt) :
    ∫⁻ p, ENNReal.ofReal (∑ n ∈ range m, lenGen Q V (WP_U3.ext Q.G.Ng_pos gc)
        (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) km ym)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) kp yp)
        n) ∂(WP_U3.binMeasure Q.G gc hc) ≤
      ENNReal.ofReal (costSum Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc)
        (jsDec Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) km ym kp yp) m) := by
  have hmn : ∀ n, Measurable fun p : (Fin (Q.w - 1 + m) → ℝ) × (Fin (Q.w - 1 + m + 1) → ℝ) =>
      ENNReal.ofReal (lenGen Q V (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc)
        (WP_U3.stripPoint p)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) km ym)
        (decSide Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) (WP_U3.stripPoint p) kp yp)
        n) := fun n =>
    (measurable_lenStep Q V _ _
      (Js := fun _ => jsDec Q (WP_U3.ext Q.G.Ng_pos gc) (WP_U3.ext Q.G.Ny_pos hc) km ym kp yp)
      (fun _ => measurable_const) (measurable_stripPoint _)
      (measurable_combZ_dec Q _ _ km ym kp yp (measurable_stripPoint _) _ _) n).ennreal_ofReal
  simp_rw [ENNReal.ofReal_sum_of_nonneg fun n _ => lenGen_nonneg Q V _ _ _ _ _ n]
  rw [lintegral_finsetSum _ fun n _ => hmn n]
  unfold costSum
  rw [ENNReal.ofReal_sum_of_nonneg fun n _ => spurCost_run_nonneg Q V hcost _ _ _ n]
  exact Finset.sum_le_sum fun n hn =>
    lintegral_lenGen_step_le Q V hcost gc hc km ym kp yp (Finset.mem_range.mp hn)

end

end TSPConstant.WP_U6c
