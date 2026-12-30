/-
Theorem Y1 in Lean (task B2, 16 December 2026), file 1: facts about the statements of
`TSPConstant3/Upper/Statements.lean` that the proof of Theorem Y1 uses.

* `measure_eq_sum_children`, `pHeight_eq_sum_children`, `pGap_eq_sum_children`: under (R1) the cells
  of the finer grid inside a cell of the coarser grid partition it, so their masses add up to its
  mass.
* `RevGrids.sum_revW`, `revW_nonneg`: the revelation weights `π(κ | c)` are nonnegative and sum to
  `1` over the decision configurations (Definition 3).
* `RevSpurParams.RJY_nonneg`, `RJY_le_one`, `RJY_mono`, `ThetaJY_nonneg`, `sum_RJY_sub`: the
  numbers `R_J` and `Θ_J` of Definition 4 (as `WP_U6a.RJ_nonneg` and its neighbours for class rows).
* `RevProblem.cost_nonneg`: condition (E) forces nonnegative costs (as `IsEdgeBound.nonneg`).
* `RevProblem.g_nonneg`: (Y1) at every state forces `g ≥ 0` (Step 3 of the proof of Proposition
  Y1.11).
-/
import TSPConstant3.Upper.Statements
import TSPConstant.Upper.Spur.Rule

open MeasureTheory Set
open scoped ENNReal

namespace TSPConstant3

open TSPConstant

noncomputable section

/-! ## Children of a cell -/

open Classical in
/-- In a finite partition `P'` of `U` into measurable sets, each lying in one set of a disjoint
family `P` of subsets of `U`, the sets of `P'` inside `P b` partition `P b`. -/
theorem measure_eq_sum_children {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {m m' : ℕ}
    (P : Fin m → Set Ω) (P' : Fin m' → Set Ω) (U : Set Ω)
    (hP : Pairwise fun b c => Disjoint (P b) (P c)) (hP' : Pairwise fun b c => Disjoint (P' b) (P' c))
    (hmeas : ∀ b', MeasurableSet (P' b')) (hU : (⋃ b', P' b') = U) (hsub : ∀ b, P b ⊆ U)
    (href : ∀ b', ∃ b, P' b' ⊆ P b) (hne : ∀ b', (P' b').Nonempty) (b : Fin m) :
    μ (P b) = ∑ b' ∈ Finset.univ.filter (fun b' => P' b' ⊆ P b), μ (P' b') := by
  classical
  have hset : P b = ⋃ b' ∈ Finset.univ.filter (fun b' => P' b' ⊆ P b), P' b' := by
    ext y
    simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
    constructor
    · intro hy
      have hyU : y ∈ ⋃ b', P' b' := hU ▸ hsub b hy
      obtain ⟨b', hb'⟩ := Set.mem_iUnion.mp hyU
      obtain ⟨c, hc⟩ := href b'
      have hbc : b = c := by
        by_contra hne'
        exact Set.disjoint_left.mp (hP hne') hy (hc hb')
      exact ⟨b', hbc ▸ hc, hb'⟩
    · rintro ⟨b', h1, h2⟩
      exact h1 h2
  rw [congrArg μ hset]
  exact measure_biUnion_finset (fun i _ j _ hij => hP' hij) fun b' _ => hmeas b'

theorem heightSet_nonempty (G : StripGrid) (b : Fin G.Ny) : (G.heightSet b).Nonempty := by
  refine ⟨G.t b.castSucc, ?_⟩
  unfold StripGrid.heightSet
  exact ⟨le_rfl, G.t_strictMono Fin.castSucc_lt_succ⟩

theorem gapSet_nonempty (G : StripGrid) (a : Fin G.Ng) : (G.gapSet a).Nonempty := by
  refine ⟨G.q a, ?_⟩
  unfold StripGrid.gapSet
  split_ifs with ha
  · exact ⟨le_rfl, G.q_strictMono (show a < ⟨a.val + 1, ha⟩ from Fin.lt_def.mpr (by simp))⟩
  · exact Set.mem_Ici.mpr le_rfl

theorem heightLaw_congr {G G' : StripGrid} (h : G.h = G'.h) : G.heightLaw = G'.heightLaw := by
  unfold StripGrid.heightLaw
  rw [h]

theorem gapLaw_congr {G G' : StripGrid} (h : G.h = G'.h) : G.gapLaw = G'.gapLaw := by
  unfold StripGrid.gapLaw
  rw [h]

theorem q_nonneg' (G : StripGrid) (a : Fin G.Ng) : 0 ≤ G.q a := by
  rw [← G.q_first]
  exact G.q_strictMono.monotone (show (⟨0, G.Ng_pos⟩ : Fin G.Ng) ≤ a from Nat.zero_le _)

theorem gapSet_subset_Ici0 (G : StripGrid) (a : Fin G.Ng) : G.gapSet a ⊆ Ici 0 := fun x hx =>
  le_trans (q_nonneg' G a) (WP_U1.gapSet_subset_Ici G a hx)

open Classical in
/-- Under (R1) the masses of the finer height cells inside a cell add up to its mass. -/
theorem pHeight_eq_sum_children {G G' : StripGrid} (hh : G.h = G'.h)
    (href : ∀ b' : Fin G'.Ny, ∃ b : Fin G.Ny, G'.heightSet b' ⊆ G.heightSet b) (b : Fin G.Ny) :
    G.pHeight b = ∑ b' ∈ Finset.univ.filter (fun b' => G'.heightSet b' ⊆ G.heightSet b),
      G'.pHeight b' := by
  have := WP_U1.isProbabilityMeasure_heightLaw G
  have h := measure_eq_sum_children G.heightLaw G.heightSet G'.heightSet (Ico 0 G.h)
    (WP_U1.heightSet_disjoint G) (WP_U1.heightSet_disjoint G')
    (WP_U3.measurableSet_heightSet G') (by rw [WP_U1.iUnion_heightSet, hh])
    (WP_U1.heightSet_subset G) href (heightSet_nonempty G') b
  unfold StripGrid.pHeight
  rw [h, ENNReal.toReal_sum (fun b' _ => measure_ne_top _ _), heightLaw_congr hh]

open Classical in
/-- Under (R1) the masses of the finer gap cells inside a cell add up to its mass. -/
theorem pGap_eq_sum_children {G G' : StripGrid} (hh : G.h = G'.h)
    (href : ∀ a' : Fin G'.Ng, ∃ a : Fin G.Ng, G'.gapSet a' ⊆ G.gapSet a) (a : Fin G.Ng) :
    G.pGap a = ∑ a' ∈ Finset.univ.filter (fun a' => G'.gapSet a' ⊆ G.gapSet a), G'.pGap a' := by
  have := WP_U1.isProbabilityMeasure_gapLaw G
  have h := measure_eq_sum_children G.gapLaw G.gapSet G'.gapSet (Ici 0)
    (WP_U1.gapSet_disjoint G) (WP_U1.gapSet_disjoint G')
    (WP_U1.measurableSet_gapSet G') (WP_U1.iUnion_gapSet G')
    (gapSet_subset_Ici0 G) href (gapSet_nonempty G') a
  unfold StripGrid.pGap
  rw [h, ENNReal.toReal_sum (fun a' _ => measure_ne_top _ _), gapLaw_congr hh]

/-! ## The revelation weights -/

namespace RevGrids

variable (R : RevGrids)

theorem pH_pos (i : Fin (R.w + R.Ly + 1)) (b : Fin (R.Gy i).Ny) : 0 < (R.Gy i).pHeight b := by
  rw [WP_U1.pHeight_eq]
  exact div_pos (sub_pos.mpr ((R.Gy i).t_strictMono Fin.castSucc_lt_succ)) (R.Gy i).h_pos

theorem pG_pos (i : Fin (R.w + R.Lg)) (a : Fin (R.Gg i).Ng) : 0 < (R.Gg i).pGap a :=
  WP_U1.pGap_pos _ a

open Classical in
/-- The height factors of a revelation weight sum to `1`. -/
theorem sum_revW_y (c : (i : Fin (R.w + R.Ly)) → Fin (R.Gy i.castSucc).Ny) :
    ∑ κ : (i : Fin (R.w + R.Ly + 1)) → Fin (R.Gy i).Ny,
      (if ∀ i : Fin (R.w + R.Ly), (R.Gy i.succ).heightSet (κ i.succ) ⊆
          (R.Gy i.castSucc).heightSet (c i) then
        (R.Gy 0).pHeight (κ 0) *
          ∏ i : Fin (R.w + R.Ly), (R.Gy i.succ).pHeight (κ i.succ) / (R.Gy i.castSucc).pHeight (c i)
      else 0) = 1 := by
  classical
  rw [← (Fin.consEquiv fun i : Fin (R.w + R.Ly + 1) => Fin (R.Gy i).Ny).sum_comp,
    Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  have hfac : ∀ (x0 : Fin (R.Gy 0).Ny) (t : (i : Fin (R.w + R.Ly)) → Fin (R.Gy i.succ).Ny),
      (if ∀ i : Fin (R.w + R.Ly), (R.Gy i.succ).heightSet (t i) ⊆
          (R.Gy i.castSucc).heightSet (c i) then
        (R.Gy 0).pHeight x0 *
          ∏ i : Fin (R.w + R.Ly), (R.Gy i.succ).pHeight (t i) / (R.Gy i.castSucc).pHeight (c i)
      else 0) = (R.Gy 0).pHeight x0 * ∏ i : Fin (R.w + R.Ly),
        (if (R.Gy i.succ).heightSet (t i) ⊆ (R.Gy i.castSucc).heightSet (c i) then
          (R.Gy i.succ).pHeight (t i) / (R.Gy i.castSucc).pHeight (c i) else 0) := by
    intro x0 t
    split_ifs with h
    · congr 1
      exact Finset.prod_congr rfl fun i _ => by simp only [h i, ite_true]
    · push_neg at h
      obtain ⟨i, hi⟩ := h
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi), mul_zero]
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [WP_U1.sum_pHeight, one_mul]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun (i : Fin (R.w + R.Ly)) (x : Fin (R.Gy i.succ).Ny) =>
      if (R.Gy i.succ).heightSet x ⊆ (R.Gy i.castSucc).heightSet (c i) then
        (R.Gy i.succ).pHeight x / (R.Gy i.castSucc).pHeight (c i) else 0)]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [← Finset.sum_filter, ← Finset.sum_div,
    ← pHeight_eq_sum_children (by rw [R.hy, R.hy]) (R.refY i) (c i)]
  exact div_self (R.pH_pos _ _).ne'

end RevGrids

open Classical in
/-- The gap factors of a revelation weight sum to `1`, for a chain of `N = M + 1` gap grids. -/
theorem sum_chain_g (N M : ℕ) (hM : M + 1 = N) (G : Fin N → StripGrid) (h : ℝ)
    (hh : ∀ i, (G i).h = h)
    (href : ∀ (i : ℕ) (hi : i + 1 < N) (a' : Fin (G ⟨i + 1, hi⟩).Ng),
      ∃ a : Fin (G ⟨i, by omega⟩).Ng, (G ⟨i + 1, hi⟩).gapSet a' ⊆ (G ⟨i, by omega⟩).gapSet a)
    (c : (i : Fin M) → Fin (G ⟨i.val, by omega⟩).Ng) :
    ∑ κ : (i : Fin N) → Fin (G i).Ng,
      (if ∀ i : Fin M, (G ⟨i.val + 1, by omega⟩).gapSet (κ ⟨i.val + 1, by omega⟩) ⊆
          (G ⟨i.val, by omega⟩).gapSet (c i) then
        (G ⟨0, by omega⟩).pGap (κ ⟨0, by omega⟩) *
          ∏ i : Fin M, (G ⟨i.val + 1, by omega⟩).pGap (κ ⟨i.val + 1, by omega⟩) /
            (G ⟨i.val, by omega⟩).pGap (c i)
      else 0) = 1 := by
  subst hM
  change ∑ κ : (i : Fin (M + 1)) → Fin (G i).Ng,
      (if ∀ i : Fin M, (G i.succ).gapSet (κ i.succ) ⊆ (G i.castSucc).gapSet (c i) then
        (G 0).pGap (κ 0) * ∏ i : Fin M, (G i.succ).pGap (κ i.succ) / (G i.castSucc).pGap (c i)
      else 0) = 1
  rw [← (Fin.consEquiv fun i : Fin (M + 1) => Fin (G i).Ng).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ]
  have hfac : ∀ (x0 : Fin (G 0).Ng) (t : (i : Fin M) → Fin (G i.succ).Ng),
      (if ∀ i : Fin M, (G i.succ).gapSet (t i) ⊆ (G i.castSucc).gapSet (c i) then
        (G 0).pGap x0 * ∏ i : Fin M, (G i.succ).pGap (t i) / (G i.castSucc).pGap (c i)
      else 0) = (G 0).pGap x0 * ∏ i : Fin M,
        (if (G i.succ).gapSet (t i) ⊆ (G i.castSucc).gapSet (c i) then
          (G i.succ).pGap (t i) / (G i.castSucc).pGap (c i) else 0) := by
    intro x0 t
    split_ifs with hc
    · congr 1
      exact Finset.prod_congr rfl fun i _ => by simp only [hc i, ite_true]
    · push_neg at hc
      obtain ⟨i, hi⟩ := hc
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ite_false]), mul_zero]
  simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [WP_U1.sum_pGap, one_mul]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (t := fun _ => Finset.univ)
    (f := fun (i : Fin M) (x : Fin (G i.succ).Ng) =>
      if (G i.succ).gapSet x ⊆ (G i.castSucc).gapSet (c i) then
        (G i.succ).pGap x / (G i.castSucc).pGap (c i) else 0)]
  refine Finset.prod_eq_one fun i _ => ?_
  have hc := pGap_eq_sum_children (G := G i.castSucc) (G' := G i.succ) (by rw [hh, hh])
    (href i.val (by omega)) (c i)
  rw [← Finset.sum_filter, ← Finset.sum_div, ← hc]
  exact div_self (WP_U1.pGap_pos _ _).ne'

namespace RevGrids

variable (R : RevGrids)

open Classical in
/-- **The revelation weights sum to `1`** (Definition 3: the children of a cell partition it). -/
theorem sum_revW (c : R.Config) : ∑ κ : R.DConf, R.revW c κ = 1 := by
  classical
  have hw := R.w_pos
  rw [Fintype.sum_prod_type]
  have hsplit : ∀ κ : R.DConf, R.revW c κ =
      (if ∀ i : Fin (R.w + R.Ly), (R.Gy i.succ).heightSet (κ.1 i.succ) ⊆
          (R.Gy i.castSucc).heightSet (c.1 i) then
        (R.Gy 0).pHeight (κ.1 0) *
          ∏ i : Fin (R.w + R.Ly), (R.Gy i.succ).pHeight (κ.1 i.succ) /
            (R.Gy i.castSucc).pHeight (c.1 i)
      else 0) *
      (if ∀ i : Fin (R.w - 1 + R.Lg), (R.Gg (R.gNext i)).gapSet (κ.2 (R.gNext i)) ⊆
          (R.Gg (Fin.castLE R.le_gap i)).gapSet (c.2 i) then
        (R.Gg R.g0).pGap (κ.2 R.g0) *
          ∏ i : Fin (R.w - 1 + R.Lg),
            (R.Gg (R.gNext i)).pGap (κ.2 (R.gNext i)) / (R.Gg (Fin.castLE R.le_gap i)).pGap (c.2 i)
      else 0) := by
    intro κ
    unfold revW compat
    split_ifs <;> first | rfl | simp_all | ring
  simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [R.sum_revW_y c.1]
  rw [one_mul]
  exact sum_chain_g (R.w + R.Lg) (R.w - 1 + R.Lg) (by omega) R.Gg R.h R.hg R.refG c.2

theorem revW_nonneg (c : R.Config) (κ : R.DConf) : 0 ≤ R.revW c κ := by
  unfold revW
  split_ifs
  · refine mul_nonneg (mul_nonneg (WP_U3.pHeight_nonneg _ _) (Finset.prod_nonneg fun i _ =>
      div_nonneg (WP_U3.pHeight_nonneg _ _) (WP_U3.pHeight_nonneg _ _)))
      (mul_nonneg (WP_U3.pGap_nonneg _ _) (Finset.prod_nonneg fun i _ =>
      div_nonneg (WP_U3.pGap_nonneg _ _) (WP_U3.pGap_nonneg _ _)))
  · exact le_rfl

end RevGrids

/-! ## `R_J`, `Θ_J` and the law of the spur class -/

namespace RevSpurParams

variable {R : RevGrids} (P : RevSpurParams R)

theorem volume_pieceY_ne_top (lo mp vp o v θ : ℝ) :
    volume {z : ℝ × ℝ | z.1 ∈ Ioc 0 lo ∧ z.2 ∈ Icc 0 R.h ∧
      2 * Real.sqrt ((mp + z.1) ^ 2 + vp + (o + z.2) ^ 2 + v) ≤ θ} ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := volume (Ioc 0 lo ×ˢ Icc 0 R.h)) ?_
    (measure_mono fun z hz => ⟨hz.1, hz.2.1⟩)
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  simp [ENNReal.mul_eq_top]

theorem pieceAreaY_nonneg (κ : R.DConf) (δ : ℤ) (p : ℕ) (hp : p < P.d) (θ : ℝ) :
    0 ≤ P.pieceAreaY κ δ p hp θ := ENNReal.toReal_nonneg

theorem pieceAreaY_mono (κ : R.DConf) (δ : ℤ) (p : ℕ) (hp : p < P.d) {θ θ' : ℝ} (hθ : θ ≤ θ') :
    P.pieceAreaY κ δ p hp θ ≤ P.pieceAreaY κ δ p hp θ' := by
  unfold pieceAreaY
  exact ENNReal.toReal_mono (volume_pieceY_ne_top _ _ _ _ _ _)
    (measure_mono fun z hz => ⟨hz.1, hz.2.1, hz.2.2.trans hθ⟩)

/-- The exponent of `R_J`: the sum of the areas of the pieces. -/
def areaSum (κ : R.DConf) (δ : ℤ) (e : ℕ) (θ : ℝ) : ℝ :=
  ∑ p ∈ Finset.range (min e P.E + 1), if hp : p < P.d then P.pieceAreaY κ δ p hp θ else 0

theorem areaSum_nonneg (κ : R.DConf) (δ : ℤ) (e : ℕ) (θ : ℝ) : 0 ≤ P.areaSum κ δ e θ :=
  Finset.sum_nonneg fun p _ => by
    split_ifs with hp
    · exact P.pieceAreaY_nonneg κ δ p hp θ
    · exact le_rfl

theorem areaSum_mono (κ : R.DConf) (δ : ℤ) (e : ℕ) {θ θ' : ℝ} (hθ : θ ≤ θ') :
    P.areaSum κ δ e θ ≤ P.areaSum κ δ e θ' :=
  Finset.sum_le_sum fun p _ => by
    split_ifs with hp
    · exact P.pieceAreaY_mono κ δ p hp hθ
    · exact le_rfl

theorem RJY_none (κ : R.DConf) (h : P.rowY κ = none) (J : ℕ) : P.RJY κ J = 0 := by
  unfold RJY
  rw [h]

theorem RJY_some (κ : R.DConf) {δ : ℤ} {e : ℕ} (h : P.rowY κ = some (δ, e)) (J : ℕ) :
    P.RJY κ J = if J = 0 then 0 else 1 - Real.exp (-P.areaSum κ δ e (P.θ J)) := by
  unfold RJY
  rw [h]
  rfl

theorem RJY_zero (κ : R.DConf) : P.RJY κ 0 = 0 := by
  rcases h : P.rowY κ with _ | ⟨δ, e⟩
  · exact P.RJY_none κ h 0
  · rw [P.RJY_some κ h, if_pos rfl]

theorem RJY_nonneg (κ : R.DConf) (J : ℕ) : 0 ≤ P.RJY κ J := by
  rcases h : P.rowY κ with _ | ⟨δ, e⟩
  · rw [P.RJY_none κ h]
  · rw [P.RJY_some κ h]
    split_ifs
    · exact le_rfl
    · rw [sub_nonneg]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (P.areaSum_nonneg κ δ e _))

theorem RJY_le_one (κ : R.DConf) (J : ℕ) : P.RJY κ J ≤ 1 := by
  rcases h : P.rowY κ with _ | ⟨δ, e⟩
  · rw [P.RJY_none κ h]; exact zero_le_one
  · rw [P.RJY_some κ h]
    split_ifs
    · exact zero_le_one
    · linarith [Real.exp_pos (-P.areaSum κ δ e (P.θ J))]

theorem RJY_mono (κ : R.DConf) {j j' : ℕ} (hjj : j ≤ j') (hj' : j' ≤ P.Nθ) :
    P.RJY κ j ≤ P.RJY κ j' := by
  rcases h : P.rowY κ with _ | ⟨δ, e⟩
  · rw [P.RJY_none κ h, P.RJY_none κ h]
  rcases eq_or_ne j 0 with rfl | hj
  · rw [P.RJY_zero κ]; exact P.RJY_nonneg κ j'
  have hj'0 : j' ≠ 0 := by omega
  rw [P.RJY_some κ h, P.RJY_some κ h, if_neg hj, if_neg hj'0]
  have hθ : P.θ j ≤ P.θ j' :=
    P.θ_strictMono.monotoneOn ⟨by omega, by omega⟩ ⟨by omega, hj'⟩ hjj
  have := Real.exp_le_exp.mpr (neg_le_neg (P.areaSum_mono κ δ e hθ))
  linarith

theorem θ_pos_of_mem {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ P.Nθ) : 0 < P.θ j := by
  rcases eq_or_lt_of_le hj1 with rfl | hlt
  · exact P.θ_pos
  · exact P.θ_pos.trans (P.θ_strictMono ⟨le_rfl, hj1.trans hj⟩ ⟨hj1, hj⟩ hlt)

theorem ThetaJY_nonneg (κ : R.DConf) {J : ℕ} (hJ : J ≤ P.Nθ) : 0 ≤ P.ThetaJY κ J := by
  unfold ThetaJY
  refine Finset.sum_nonneg fun j hj => ?_
  obtain ⟨hj1, hjJ⟩ := Finset.mem_Icc.mp hj
  exact mul_nonneg (sub_nonneg.mpr (P.RJY_mono κ (Nat.sub_le j 1) (hjJ.trans hJ)))
    (P.θ_pos_of_mem hj1 (hjJ.trans hJ)).le

/-- The law of the spur class of a designated point with the decision configuration `κ`
(Lemma Y1.5): `R_j - R_{j-1}` for `1 ≤ j ≤ N_θ`, `1 - R_{N_θ}` for `j = N_θ + 1`, `0` otherwise
(without a row every `R_J` is `0`, so the class is `N_θ + 1`). -/
def spurWY (κ : R.DConf) (j : ℕ) : ℝ :=
  if j ≤ P.Nθ then P.RJY κ j - P.RJY κ (j - 1) else if j = P.Nθ + 1 then 1 - P.RJY κ P.Nθ else 0

theorem spurWY_of_le (κ : R.DConf) {j : ℕ} (hj : j ≤ P.Nθ) :
    P.spurWY κ j = P.RJY κ j - P.RJY κ (j - 1) := by
  simp [spurWY, hj]

theorem spurWY_nonneg (κ : R.DConf) (j : ℕ) : 0 ≤ P.spurWY κ j := by
  unfold spurWY
  split_ifs with h1 h2
  · exact sub_nonneg.mpr (P.RJY_mono κ (Nat.sub_le j 1) h1)
  · exact sub_nonneg.mpr (P.RJY_le_one κ _)
  · exact le_rfl

theorem sum_RJY_sub (κ : R.DConf) (J : ℕ) :
    ∑ j ∈ Finset.Icc 1 J, (P.RJY κ j - P.RJY κ (j - 1)) = P.RJY κ J := by
  induction J with
  | zero => simp [P.RJY_zero κ]
  | succ J ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.add_sub_cancel]
    ring

theorem sum_spurWY (κ : R.DConf) : ∑ j ∈ Finset.range (P.Nθ + 2), P.spurWY κ j = 1 := by
  rw [Finset.sum_range_succ, Finset.sum_congr rfl fun j hj =>
    P.spurWY_of_le κ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
    WP_U6a.sum_range_sub_pred, P.RJY_zero κ]
  simp [spurWY]

theorem sum_spurWY_fin (κ : R.DConf) :
    ∑ j : Fin (P.Nθ + 2), P.spurWY κ j.val = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => P.spurWY κ j), P.sum_spurWY κ]

/-- The mean of the bracket over the spur class: with the spur for `1 ≤ j ≤ J` (cost `θ_j + B`)
and without it otherwise (cost `A`), the mean is the bracket of (Y1). -/
theorem sum_spurWY_mul (κ : R.DConf) {J : ℕ} (hJ : J ≤ P.Nθ) (A B : ℝ) :
    ∑ j ∈ Finset.range (P.Nθ + 2),
        P.spurWY κ j * (if 1 ≤ j ∧ j ≤ J then P.θ j + B else A) =
      (1 - P.RJY κ J) * A + P.RJY κ J * B + P.ThetaJY κ J := by
  have hsplit : ∀ j, P.spurWY κ j * (if 1 ≤ j ∧ j ≤ J then P.θ j + B else A) =
      P.spurWY κ j * A +
        (if j ∈ Finset.Icc 1 J then P.spurWY κ j * (P.θ j + B - A) else 0) := by
    intro j
    simp only [Finset.mem_Icc]
    split_ifs <;> ring
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, P.sum_spurWY, one_mul, ← Finset.sum_filter]
  have hfil : (Finset.range (P.Nθ + 2)).filter (fun j => j ∈ Finset.Icc 1 J) =
      Finset.Icc 1 J := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    omega
  rw [hfil, Finset.sum_congr rfl fun j hj =>
    by rw [P.spurWY_of_le κ ((Finset.mem_Icc.mp hj).2.trans hJ)]]
  have h2 : ∑ j ∈ Finset.Icc 1 J, (P.RJY κ j - P.RJY κ (j - 1)) * (P.θ j + B - A) =
      P.ThetaJY κ J + (∑ j ∈ Finset.Icc 1 J, (P.RJY κ j - P.RJY κ (j - 1))) * (B - A) := by
    rw [Finset.sum_mul, ThetaJY, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [h2, P.sum_RJY_sub]
  ring

end RevSpurParams

/-! ## Costs and `g` -/

namespace RevProblem

variable (Q : RevProblem)

/-- Condition (E) forces nonnegative costs: an edge has a positive expected length, because two
independent heights with cell laws differ almost surely (as `IsEdgeBound.nonneg`). -/
theorem cost_nonneg (hcost : Q.IsCellEdgeBound) (e : Edge Q.R.w) (κ : Q.R.DConf) :
    0 ≤ Q.cost e κ := by
  by_contra hneg
  rw [not_le] at hneg
  have h := hcost e κ
  rw [ENNReal.ofReal_of_nonpos hneg.le] at h
  set i := e.1.1.val
  set j := e.1.2.val
  set G1 := Q.R.Gy (Q.R.yIdx i (by have := e.1.1.isLt; omega))
  set b1 := κ.1 (Q.R.yIdx i (by have := e.1.1.isLt; omega))
  set G2 := Q.R.Gy (Q.R.yIdx j (by have := e.1.2.isLt; omega))
  set b2 := κ.1 (Q.R.yIdx j (by have := e.1.2.isLt; omega))
  have := WP_U1.isProbabilityMeasure_heightClassLaw G1
  have := WP_U1.isProbabilityMeasure_heightClassLaw G2
  have := WP_U1.isProbabilityMeasure_gapClassLaw (Q.R.Gg ⟨0, by have := Q.R.w_pos; omega⟩)
  have hprob : ∀ l : Fin (j - i), IsProbabilityMeasure
      ((Q.R.Gg (Q.R.gIdx (i + l) (by have := l.isLt; have := e.1.2.isLt; omega))).gapClassLaw
        (κ.2 (Q.R.gIdx (i + l) (by have := l.isLt; have := e.1.2.isLt; omega)))) :=
    fun l => WP_U1.isProbabilityMeasure_gapClassLaw _ _
  have hle : ∫⁻ x : (Fin (j - i) → ℝ) × (ℝ × ℝ), ENNReal.ofReal |x.2.1 - x.2.2|
      ∂((Measure.pi fun l : Fin (j - i) =>
            (Q.R.Gg (Q.R.gIdx (i + l) (by have := l.isLt; have := e.1.2.isLt; omega))).gapClassLaw
              (κ.2 (Q.R.gIdx (i + l) (by have := l.isLt; have := e.1.2.isLt; omega)))).prod
          ((G1.heightClassLaw b1).prod (G2.heightClassLaw b2))) = 0 := by
    refine le_antisymm (le_trans (lintegral_mono fun x => ENNReal.ofReal_le_ofReal ?_) h) zero_le
    exact Real.abs_le_sqrt (by nlinarith [sq_nonneg (∑ l, x.1 l)])
  have hmeas : Measurable fun y : ℝ × ℝ => ENNReal.ofReal |y.1 - y.2| :=
    ENNReal.measurable_ofReal.comp ((measurable_fst.sub measurable_snd).abs)
  rw [measurePreserving_snd.lintegral_comp hmeas, lintegral_eq_zero_iff hmeas] at hle
  have hdiag : ((G1.heightClassLaw b1).prod (G2.heightClassLaw b2)) {y | y.1 = y.2} = 0 := by
    rw [Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun y => ?_)
    have hpre : Prod.mk y ⁻¹' {y : ℝ × ℝ | y.1 = y.2} = {y} := by
      ext z
      simp [eq_comm]
    change (G2.heightClassLaw b2) (Prod.mk y ⁻¹' {y : ℝ × ℝ | y.1 = y.2}) = 0
    rw [hpre, WP_U1.heightClassLaw_eq_cond, ProbabilityTheory.cond_apply (WP_U3.measurableSet_heightSet G2 b2)]
    rw [measure_mono_null Set.inter_subset_right (Real.volume_singleton), mul_zero]
  have hne : ∀ᵐ y ∂((G1.heightClassLaw b1).prod (G2.heightClassLaw b2)), y.1 ≠ y.2 :=
    measure_eq_zero_iff_ae_notMem.mp hdiag
  obtain ⟨y, hy1, hy2⟩ := (hle.and hne).exists
  simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hy1
  exact hy2 hy1

theorem choiceCostY_nonneg (hcost : Q.IsCellEdgeBound) (κ : Q.R.DConf) (ch : List (Edge Q.R.w)) :
    0 ≤ Q.choiceCostY κ ch :=
  List.sum_nonneg fun x hx => by
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact Q.cost_nonneg hcost e κ

theorem le_bestValueY (hcost : Q.IsCellEdgeBound) (V : Q.State → ℝ) {m : ℝ} (hm : ∀ s, m ≤ V s)
    (f : Q.A.F) (κ : Q.R.DConf) : m ≤ Q.bestValueY V f κ := by
  obtain ⟨p, _, hp⟩ := WP_U3.exists_mem_listMin_eq
    (fun p : List (Edge Q.R.w) × Q.A.F => Q.choiceCostY κ p.1 + V (p.2, Q.R.shift κ))
    (Q.A.trans f) (Q.A.trans_ne f)
  unfold bestValueY
  rw [← hp]
  linarith [Q.choiceCostY_nonneg hcost κ p.1, hm (p.2, Q.R.shift κ)]

theorem le_termY (hcost : Q.IsCellEdgeBound) (V : Q.State → ℝ) {m : ℝ} (hm : ∀ s, m ≤ V s)
    (s : Q.State) (κ : Q.R.DConf) : m ≤ Q.termY V s κ := by
  unfold termY
  rcases Q.A.spurTo s.1 with _ | f'
  · exact Q.le_bestValueY hcost V hm _ _
  rcases Q.P.rowY κ with _ | ρ
  · exact Q.le_bestValueY hcost V hm _ _
  dsimp only
  refine Finset.le_inf' _ _ fun J hJ => ?_
  have hJ' : J ≤ Q.P.Nθ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hJ)
  have h1 := Q.le_bestValueY hcost V hm s.1 κ
  have h2 := Q.le_bestValueY hcost V hm f' κ
  have hR0 := Q.P.RJY_nonneg κ J
  have hR1 := Q.P.RJY_le_one κ J
  have hT := Q.P.ThetaJY_nonneg κ hJ'
  nlinarith

/-- (Y1) at every state forces `g ≥ 0`, for any table `V` (Step 3 of the proof of Proposition
Y1.11: at a state with the smallest value of `V` every bracket is at least that value). -/
theorem g_nonneg (hcost : Q.IsCellEdgeBound) (V : Q.State → ℝ) {g : ℝ}
    (hcert : ∀ s, Q.certOpY V s ≤ V s + g) : 0 ≤ g := by
  have hw := Q.R.w_pos
  obtain ⟨c0⟩ : Nonempty Q.R.Config :=
    ⟨(fun i => ⟨0, (Q.R.Gy i.castSucc).Ny_pos⟩, fun i => ⟨0, (Q.R.Gg _).Ng_pos⟩)⟩
  have hne : (Finset.univ : Finset Q.State).Nonempty := ⟨(Q.A.start, c0), Finset.mem_univ _⟩
  obtain ⟨s₀, -, hs₀⟩ := Finset.exists_min_image Finset.univ V hne
  have hm : ∀ s, V s₀ ≤ V s := fun s => hs₀ s (Finset.mem_univ s)
  have hlow : V s₀ ≤ Q.certOpY V s₀ := by
    unfold certOpY
    calc V s₀ = ∑ κ : Q.R.DConf, Q.R.revW s₀.2 κ * V s₀ := by
          rw [← Finset.sum_mul, Q.R.sum_revW, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun κ _ =>
          mul_le_mul_of_nonneg_left (Q.le_termY hcost V hm s₀ κ) (Q.R.revW_nonneg _ _)
  linarith [hcert s₀]

end RevProblem

end

end TSPConstant3
